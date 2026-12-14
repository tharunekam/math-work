# Reader review history

The initial41,435-byte reader and its25-case test source remain byte-preserved under `frozen-v1/`; the original v1 freeze, result, missing-input refusal and raw streams are retained.

Independent review identified three control/transport hardening requirements: reject additional importable code before importing the original pinned parser; check the zero CRC of empty ZIP directories; and reject adapter/harness code paths located inside extracted receipt evidence. Only these guards change in the final reader. The original validators, source/runtime pins, theorem contracts, mathematical gates, raw command requirements and object-body limitations remain unchanged.

The intermediate30-case and31-case test summaries are retained. During development, the31-case run reused the synthetic missing-input fixture filenames from the30-case run. Therefore the30-case summary's three prior raw-file references are historical hashes, not currently available matching payloads; it is superseded and must not be cited as a complete preserved raw execution packet. The31-case summary matches the retained `focused-missing-input-refusal-v2.*` files. These were deliberately missing-input offline fixtures, never actual proof/artifact authentication attempts. No original native evidence or production failure was overwritten.

The final test uses new exclusive-create filenames and refuses to overwrite any report/stream. Its own34-case report and raw missing-input refusal are the authoritative focused test packet for final source review. These tests provide no native mathematical acceptance. The original native ZIP has not been downloaded or read by this development task.
