# Independent finite checks for the square-root cutoff

The Python enumerator at commit 28ebbd947518a7ba179c4a2ff3cd9fa8d7e918d4 generated the 20 rows in `counts.jsonl` with exit status 0. It enumerates prime pairs using prime-prefix counts and handles the possible residuals with more than two prime factors separately. On the two smallest limits it also checked every input directly.

```sh
python3 check_averages.py --limits 1000 10000 100000 1000000 10000000 > counts.jsonl
node verify_spf.mjs counts.jsonl
```

The independent verifier enumerates every odd composite residual by its least prime factor, then binary searches the two sorted sets of distinct eligible shifts. All 20 parity pairs agreed. The comparison was run in V8 using the committed verification body, with the captured JSONL as input and equality assertions injected in place of the Node imports. `spf-replay.jsonl` contains its output. The source of the Python calculation has SHA-256 81cd0545188ec1eaac261d201ce735828978be50bbee6216c09c29f7702c6b98 and its JSONL output has SHA-256 ba52ef147a72e3127627f46ce88341f75c1c70ddf04a1420e17b1f87fa024552.

At ten million, the cutoff 99√n/100 leaves 185,561 incidences on even inputs and 184,485 on odd inputs. Counts are over pairs consisting of an input and a distinct surviving composite residual. These calculations check the finite counting identities used in the analytic argument.
