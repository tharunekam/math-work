pwd() { cygpath -m "$(builtin pwd "$@")"; }
python3() { python -X utf8 "$@"; }
timeout() { /usr/bin/timeout.exe "$@"; }
export -f pwd python3 timeout
