#!/bin/bash
cd /mnt/data/six-million-replay
/usr/bin/time -f 'elapsed_seconds=%e\nuser_seconds=%U\nsystem_seconds=%S\nexit_code=%x' -o repeat-timings.txt timeout 110 node six-million.mjs > repeat-stdout.json 2> repeat-stderr.txt
rc=$?
printf 'process_exit=%s\n' "$rc" > repeat-exit.txt
cmp verified-six-million.json repeat-stdout.json
printf 'cmp_exit=%s\n' "$?" >> repeat-exit.txt
