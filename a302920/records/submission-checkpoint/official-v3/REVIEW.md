# Static review request for the staged v3 supervisor

The unmodified checker command, proof, target, six checker files and four data files match v2. The 12 input paths share the v2 file inodes. They are frozen by workflow; the supervisor revalidates hashes before and after any execution. It preserves v2, the genuine Lake artefacts, the recorded older extra2 snapshot limitation, and the official 1,200-second target and 1,800-second submission timeouts.

The wrapper acquires the existing exclusive runtime lock for its full operation. Preflight records samples once per second for 30 seconds; any MemAvailable sample below 5 GiB returns 75 before checker launch. The run maintains a 1 GiB host reserve, a 3 GiB own anonymous-memory ceiling and the existing 3,300-second outer timeout.

The supervisor records Linux proc stat fields 3 (state), 6 (session), 10/12 (minor/major faults), 14/15 (user/system ticks), 22 (start time), and 52 (raw wait status; decoded only for a dead/zombie state). It identifies the proof compiler by session, start time, PID and its exact OMASubmission argument. A system OOM normally stops the owned session. A single two-second grace is available only if the previously observed heavy proof compiler (at least 256 MiB anonymous) is dead/zombie or absent, the host reserve is intact, and remaining live members have known anonymous usage totaling below 256 MiB. The grace never extends.

Signal delivery uses pidfds checked against session and start time. Capability checks occur before launching any child. Signal events, cleanup failures, raw official verdict and resource classification are kept separately. A natural official acceptance may stand if no supervision signal was actually delivered. A recorded kill/137 or OOM-associated nonzero result receives a resource label. Unexpected residual submission files are identified by path and hash; the supervisor does not automatically remove them.

Review the child identity/death criteria, thresholds, exit classification and PID fencing before authorizing an actual run. Only static syntax/source and input hash checks have been performed. No lock, runtime, compiler, supervisory preflight, or test run was invoked.

| File | SHA256 |
| --- | --- |
| v3 run_check.py | ba7577f6d9d3d19b92c812a3f4844a421ddd8997894807f8e31bbce66884d570 |
| v2 run_check.py | be7e0fe58361e1d26b80dd46e415242fd004b729917bdd355e2b4e53c4535d72 |
| pins.json (unchanged) | 5e24d79834f106cd0fcd7c31f42c0e180573b7bb4689da5feadd191e649b7172 |
| proof | 99a5085118bc3e229d6dca3e2f1c99dbcbfa5ac06aba5e91050ac953cb53b16f |
| statement | 128aa25d98edbd3915d73e97d9f1c13aa9f7f27c8ca3c0c9ff5bc61702494229 |
