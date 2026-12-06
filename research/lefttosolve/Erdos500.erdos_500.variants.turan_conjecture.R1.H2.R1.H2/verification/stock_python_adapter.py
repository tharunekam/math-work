"""Run the unchanged stock checker's Python calls with POSIX text newlines.

The outer launcher must invoke this file with actual CPython -I -X utf8.
The adapter accepts only the two forms used by the pinned stock checker,
python3 -I -c CODE ARGS... and python3 -I SCRIPT ARGS....
Binary standard-stream access remains untouched.
"""

import builtins
import runpy
import sys
import types


def main():
    if not sys.flags.isolated or not sys.flags.utf8_mode:
        raise SystemExit("stock adapter requires interpreter -I -X utf8")
    args = sys.argv[1:]
    if not args or args[0] != "-I":
        raise SystemExit("stock adapter requires the original -I argument")
    args = args[1:]
    if not args:
        raise SystemExit("stock adapter requires a command or script")
    sys.stdin.reconfigure(encoding="utf-8", errors="surrogateescape", newline="\n")
    sys.stdout.reconfigure(encoding="utf-8", errors="surrogateescape", newline="\n")
    sys.stderr.reconfigure(encoding="utf-8", errors="backslashreplace", newline="\n")
    if args[0] == "-c":
        if len(args) < 2:
            raise SystemExit("stock adapter requires code after -c")
        code = compile(args[1], "<string>", "exec")
        sys.argv = ["-c", *args[2:]]
        module = types.ModuleType("__main__")
        module.__dict__["__builtins__"] = builtins.__dict__
        sys.modules["__main__"] = module
        exec(code, module.__dict__)
    else:
        if args[0].startswith("-"):
            raise SystemExit("unsupported stock Python invocation")
        sys.argv = args
        runpy.run_path(args[0], run_name="__main__")


if __name__ == "__main__":
    main()
