#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{DataCommand, Route};
#[cfg(not(verus_keep_ghost))]
use chrono_judge_mixed::{DataCommand, Route};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Keep an unnegotiated stream on its original path. Only a validated offer
/// may select the file-aware adapter. Never repeat an operation after failure.
fn channel<C, I, T, A, B>(offer:Option<C>, input:I, plain:A, negotiated:B) -> (out:T)
    where A:FnOnce(I)->T, B:FnOnce(C,I)->T,
    requires match offer { None=>plain.requires((input,)), Some(c)=>negotiated.requires((c,input)) },
    ensures match offer { None=>plain.ensures((input,),out), Some(c)=>negotiated.ensures((c,input),out) },
{
    match offer { None=>plain(input), Some(c)=>negotiated(c,input) }
}

/// Account for escaped JSON bytes as the encoder produces them.
fn fits(used:usize, incoming:usize, limit:usize) -> (ok:bool)
    ensures ok == (used + incoming <= limit),
{
    used <= limit && incoming <= limit - used
}

/// Give the selected data command the original input and return its exact result.
pub fn run_data<I,T,D,P,R,C>(command: DataCommand, input:I, documents:D, plan:P, report:R, classify:C) -> (out:T)
    where D:FnOnce(I)->T, P:FnOnce(I)->T, R:FnOnce(I)->T, C:FnOnce(I)->T,
    requires match command {
        DataCommand::Documents=>documents.requires((input,)), DataCommand::Plan=>plan.requires((input,)),
        DataCommand::Report=>report.requires((input,)), DataCommand::Classify=>classify.requires((input,)),
    },
    ensures match command {
        DataCommand::Documents=>documents.ensures((input,),out), DataCommand::Plan=>plan.ensures((input,),out),
        DataCommand::Report=>report.ensures((input,),out), DataCommand::Classify=>classify.ensures((input,),out),
    },
{
    match command {
        DataCommand::Documents => documents(input),
        DataCommand::Plan => plan(input),
        DataCommand::Report => report(input),
        DataCommand::Classify => classify(input),
    }
}

/// Each admitted command invokes exactly the selected interface with its original argument.
pub fn dispatch<'a,V,D,U,X>(route: Route<'a>, version: V, data: D, usage: U, delegate: X)
    -> (status: u8)
    where V: FnOnce() -> u8, D: FnOnce(DataCommand) -> u8, U: FnOnce(&'a str), X: FnOnce(bool) -> u8,
    requires match route {
        Route::Version => version.requires(()),
        Route::Data(Ok(command)) => data.requires((command,)),
        Route::Data(Err(label)) => usage.requires((label,)),
        Route::Prepare => delegate.requires((true,)),
        Route::Pipeline => delegate.requires((false,)),
    },
    ensures match route {
        Route::Version => version.ensures((),status),
        Route::Data(Ok(command)) => data.ensures((command,),status),
        Route::Data(Err(_)) => status == 2,
        Route::Prepare => delegate.ensures((true,),status),
        Route::Pipeline => delegate.ensures((false,),status),
    },
{
    match route {
        Route::Version => version(),
        Route::Data(Ok(command)) => data(command),
        Route::Data(Err(label)) => { usage(label); 2 }
        Route::Prepare => delegate(true),
        Route::Pipeline => delegate(false),
    }
}
}

#[cfg(not(verus_keep_ghost))]
struct Reply {
    bytes: Vec<u8>,
    limit: usize,
}

#[cfg(not(verus_keep_ghost))]
impl std::io::Write for Reply {
    // verus-boundary c4d0bd48ffe8ccc6a912457881c0c5a265d2a6eda0af3556a72a2fb52dd3d8ab Pass the encoder's exact fragment to fits before extending the reply buffer.
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        if !fits(self.bytes.len(), data.len(), self.limit) {
            return Err(std::io::Error::other(
                "bulk payload exceeds negotiated limit",
            ));
        }
        self.bytes.extend_from_slice(data);
        Ok(data.len())
    }

    // verus-boundary 1bd2e63291413aeda08e2410f484132245ec88733773942981a095fb49cc00de Forward the buffer flush to the standard library vector writer.
    fn flush(&mut self) -> std::io::Result<()> {
        self.bytes.flush()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a51a18ceb5c411e3f31c4e722cd747b96b6b0e5e2ed707c4a8810d6c186de5a2 Bind the selected operation's optional chrono-bulk receiver and the original streams to run_data and serde_json.
fn data(operation: &str, command: DataCommand) -> Result<(), String> {
    use chrono_bulk::{MAX_BYTES, Receiver};
    use chrono_judge_mixed::Input;
    use std::io::Write;
    let offer = Receiver::from_env(operation, MAX_BYTES, MAX_BYTES)?;
    let input = channel(
        offer.as_ref(),
        std::io::stdin().lock(),
        Input::from,
        Input::negotiated,
    );
    let result = run_data(
        command,
        input,
        chrono_judge_mixed::document_paths,
        chrono_judge_mixed::native::plan,
        chrono_judge_mixed::native::report,
        chrono_judge_mixed::classify_query,
    );
    chrono_judge_mixed::on_success(result, |value| {
        channel(
            offer,
            (std::io::stdout().lock(), value),
            |(mut output, value)| {
                serde_json::to_writer(&mut output, &value).map_err(|e| e.to_string())?;
                output.flush().map_err(|e| e.to_string())
            },
            |rx, (output, value)| {
                let mut reply = Reply {
                    bytes: Vec::new(),
                    limit: rx.response_limit() as usize,
                };
                serde_json::to_writer(&mut reply, &value).map_err(|e| e.to_string())?;
                rx.write(output, &reply.bytes)
            },
        )
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0495543fe6294c7ff54dc70e4a76c166eda000e9e69552eca5371ca5734266a3 Read OS arguments and streams, write JSON or execute the selected process. route, dispatch, run_data and data_exit govern selection and status.
fn main() -> std::process::ExitCode {
    use std::io::Write;
    use std::os::unix::process::CommandExt;
    use std::process::Command;
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let mut args = arguments.iter();
    let name = args.next().and_then(|arg| arg.to_str());
    let route = chrono_judge_mixed::route(name, args.len());
    dispatch(
        route,
        || {
            let mut out = std::io::stdout().lock();
            let written = out.write_all(
                concat!("chrono-judge-mixed ", env!("CARGO_PKG_VERSION"), "\n").as_bytes(),
            );
            let flushed = chrono_judge_mixed::on_success(written, |()| out.flush());
            let (status, error) = chrono_judge_mixed::data_exit(flushed);
            if let Some(error) = error {
                let _ = writeln!(
                    std::io::stderr().lock(),
                    "chrono-judge-mixed: write stdout: {error}"
                );
            }
            status
        },
        |command| {
            let (status, error) =
                chrono_judge_mixed::data_exit(data(name.unwrap_or_default(), command));
            if let Some(error) = error {
                eprintln!("{error}");
            }
            status
        },
        |label| eprintln!("E_USAGE: {label} reads one JSON object from stdin"),
        |prepare| {
            let (status, program, error) =
                chrono_judge_mixed::delegation_failure(std::env::current_exe, |executable| {
                    let request = chrono_judge_mixed::invocation(
                        prepare,
                        &executable,
                        env!("CARGO_PKG_VERSION"),
                        &arguments,
                    );
                    let mut command = Command::new(request.program);
                    command
                        .args(request.prefix.iter().map(|arg| match arg {
                            chrono_judge_mixed::Argument::Text(text) => std::ffi::OsStr::new(text),
                            chrono_judge_mixed::Argument::Executable(path) => path.as_os_str(),
                        }))
                        .args(request.forwarded);
                    (request.program, command.exec())
                });
            eprintln!("{program}: {error}");
            status
        },
    )
    .into()
}
