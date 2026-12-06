"""Portable byte-level checks for the stock Python text-stream adapter."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_stock_python_adapter.py ADAPTER.py")
    adapter = Path(sys.argv[1]).resolve()
    raw = adapter.read_bytes()
    environment = os.environ.copy()
    environment["PYTHONUTF8"] = "0"
    completed = []

    def check(name, arguments, expected_stdout, expected_stderr=b"", status=0, data=b""):
        command = [sys.executable, "-I", "-X", "utf8", str(adapter), *arguments]
        result = subprocess.run(command, input=data, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=environment,
                                timeout=15, check=False)
        if (result.returncode, result.stdout, result.stderr) != (
                status, expected_stdout, expected_stderr):
            raise AssertionError((name, result.returncode, result.stdout, result.stderr))
        completed.append(name)

    check("isolated_utf8", ["-I", "-c",
          "import sys; assert sys.flags.isolated == 1; "
          "assert sys.flags.utf8_mode == 1; print('OMA_FIELD')"],
          b"OMA_FIELD\n")
    check("unicode_lf", ["-I", "-c",
          "import sys; print('\\u2200\\u03b5>0'); print('\\u03b4', file=sys.stderr)"],
          "\u2200\u03b5>0\n".encode(), "\u03b4\n".encode())
    check("binary_untouched", ["-I", "-c",
          "import sys; sys.stdout.buffer.write(b'\\x00\\xff\\r\\n'); "
          "sys.stderr.buffer.write(b'\\xfe\\r\\n')"],
          b"\x00\xff\r\n", b"\xfe\r\n")
    sample = b"\x00\xff\r\nline\n"
    check("binary_stdin", ["-I", "-c",
          "import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())"],
          sample, data=sample)
    check("text_stdin_lf_policy", ["-I", "-c",
          "import sys; sys.stdout.write(sys.stdin.read())"],
          b"a\r\nb\rc\n", data=b"a\r\nb\rc\n")
    check("command_argv", ["-I", "-c",
          "import sys; assert sys.argv == ['-c', 'two words', '\\u03bb', 'line\\nvalue']; "
          "print('argv-ok')", "two words", "\u03bb", "line\nvalue"],
          b"argv-ok\n")
    check("exit_status", ["-I", "-c",
          "import sys; print('before'); print('failure', file=sys.stderr); sys.exit(7)"],
          b"before\n", b"failure\n", status=7)
    with tempfile.TemporaryDirectory(prefix="stock adapter ") as directory:
        script = Path(directory) / "script \u03bb.py"
        script.write_bytes(
            b"import pathlib, sys\n"
            b"assert __name__ == '__main__'\n"
            b"assert pathlib.Path(sys.argv[0]).resolve() == pathlib.Path(__file__).resolve()\n"
            b"assert sys.argv[1:] == ['one two', '\\u03bb']\n"
            b"assert sys.flags.isolated == 1\n"
            b"print('script-\\u2713')\n"
        )
        check("script_mode", ["-I", str(script), "one two", "\u03bb"],
              "script-\u2713\n".encode())
    print(json.dumps({
        "adapter_bytes": len(raw),
        "adapter_sha256": hashlib.sha256(raw).hexdigest(),
        "python": sys.version,
        "platform": sys.platform,
        "passed": completed,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
