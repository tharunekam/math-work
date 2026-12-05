# Replaying the original ownership planner when the shell is offline

The preferred command is Python 3 on `tools/agent_claims.py` from the working repository. The fallback below ran the exact same Python source when the registered shell was offline. It was first checked against the previously committed CPython proposal with output blob `ec28f755d15b8c2d0752682477fdde681fc7a778`. It then produced generation six and its verified heartbeats. The planner proposes bytes; it does not update a reference.

Fetch the following three immutable blobs by SHA with the GitHub connector and retain their decoded `structuredContent.content` strings for the duration of the task.

| Repository | Blob | Contents |
| --- | --- | --- |
| tharunekam/math-work | `03eace2012e8420453fafd4702a0f93d5927b545` | Original Python planner |
| brython-dev/brython | `d445cb4a06f9964291d79db0ec53d69ae25c9e79` | JavaScript runtime |
| brython-dev/brython | `8e4f8c1ab398880c4f6a60172fa0e41f2d850eea` | Standard library |

Both runtime blobs come from commit `219472a53e3a6d8d3c17e1e1deb676245f74ecad`. Run the planner in a fresh isolated JavaScript cell. Pass read-only input snapshots. Capture just the output sink before removing host tool, network and session-store bindings. This is the initialization used for the verified proposals.

```javascript
function init(vm,lib){for(const k of ['tools','ALL_TOOLS','text','content','image','audio','generatedImage','store','load','notify','yield_control','exit','as_settled','stream_settled','setTimeout','clearTimeout'])delete globalThis[k];globalThis.window=globalThis;globalThis.self=globalThis;globalThis.console={log(){},error(){},warn(){},debug(){},info(){}};globalThis.addEventListener=()=>{};globalThis.queueMicrotask=()=>{};globalThis.name="";globalThis.Event=class Event{};globalThis.CustomEvent=class CustomEvent{};globalThis.Node=class Node{};globalThis.dispatchEvent=()=>{};globalThis.location={href:'https://python.invalid/index.html',origin:'https://python.invalid',pathname:'/index.html'};globalThis.URL=class URL{constructor(s){let v=/^([^:]+):\/\/([^/]+)([^?#]*)?/.exec(s);if(!v)throw Error("relative url unsupported");this.protocol=v[1]+":";this.host=v[2];this.origin=v[1]+"://"+v[2];this.pathname=v[3]||"/";this.search="";this.hash="";this.href=s;}};globalThis.__BRYTHON__={brython_path:'https://python.invalid/'};Function(vm)();globalThis.document.dispatchEvent=()=>{};globalThis.$B=globalThis.__BRYTHON__;Function(lib)();return globalThis.__BRYTHON__;}
```

The Python driver is

```python
import json
from browser import window
import planner
inputs = window.plannerInputs
proposal = planner.plan(inputs[0].encode(), json.loads(inputs[1]), inputs[2], inputs[3], legacy_raw=inputs[4].encode(), legacy_head=inputs[5], legacy_blob=inputs[6])
encoded = json.dumps(proposal, ensure_ascii=False)

```

The seven strings in `globalThis.plannerInputs` are, in order, the exact modern registry file, action JSON, modern branch head, modern file blob, exact legacy registry file, legacy branch head and legacy file blob. After the isolated initialization, make the planner module available as follows.

```javascript
const B = init(runtimeSource, standardLibrarySource);
B.update_VFS({planner: ['.py', plannerSource, ['argparse', 'datetime', 'hashlib', 'json', 'pathlib', 're']]});
globalThis.plannerInputs = readOnlyInputStrings;
const module = B.runPythonSource(pythonDriver, {id: 'w58PlannerReplay'});
const proposal = JSON.parse(B.module_getattr(module, 'encoded'));
emitProposal(proposal);
```

Use a separate cell for the Git transaction. Recheck the current registry heads and the worker execution token, validate the expected generation and planner status, and compare the new Git blob hash with `proposal.new_blob`. Apply the UTF-8 `proposal.content` bytes to the official registry only through a fast-forward expected-head update. Read the actual lease, generation, checkpoint and expiry back from GitHub. Superseded generation-five outputs are inapplicable. Scheduling and checker status are independent of this read-only proposal generation.
