/* Read-only fallback for a transient JavaScript executor without a native Python process.
 * Evaluate this expression to obtain planRegistry. Supply getBlob(repository, sha) returning exact UTF-8 text.
 * The only Python application executed is the repository's immutable official planner. The caller retains
 * responsibility for ref leases, independent output-blob validation and post-update readback.
 */
(async function planRegistry({getBlob, state, legacy, action}) {
  const runtimeRepo = "brython-dev/brython";
  const coreOid = "a95f861fffe1aacb0ebc2eb0dfb95ce85ac95150";
  const libraryOid = "4cba3187d14f929c2f08972ac388d774b60d6bf6";
  const plannerOid = "542477b7681c3b2c082689038e4fd6d59bc5a66b";
  const [originalCore, standardLibrary, planner] = await Promise.all([
    getBlob(runtimeRepo, coreOid),
    getBlob(runtimeRepo, libraryOid),
    getBlob("tharunekam/math-work", plannerOid)
  ]);

  // Brython 3.14.3's bytes.startswith tuple branch shadows the prefix parameter before use.
  // Evaluate tuple alternatives independently, as CPython does. Test byte and tuple forms below.
  const first = originalCore.indexOf("}else if($B.is_tuple(prefix)){let items=[]");
  const last = originalCore.indexOf('}else{\n$B.RAISE(_b_.TypeError,"startswith first arg must be bytes', first);
  if (first < 0 || last < 0) throw Error("unexpected pinned Brython core");
  const core = originalCore.slice(0, first) +
    "}else if($B.is_tuple(prefix)){return prefix.some(p=>startswith.call(cls,self,p,start))" +
    originalCore.slice(last);
  const host = "globalThis.console={log(){},warn(){},error(){},debug(){},info(){},time(){},timeEnd(){}};globalThis.window=globalThis;globalThis.self=globalThis;globalThis.__BRYTHON__={};globalThis.location={href:\"https://localhost/driver\",origin:\"https://localhost\",pathname:\"/driver\"};globalThis.navigator={userLanguage:\"en\",language:\"en\",languages:[\"en\"]};globalThis.document={currentScript:{src:\"https://localhost/brython.js\"},querySelectorAll:()=>[],getElementsByTagName:()=>[{src:\"https://localhost/brython.js\"}],addEventListener(){},body:{},documentElement:{},createElement(){return {}}};globalThis.addEventListener=()=>{};globalThis.performance={now:()=>Date.now()};globalThis.CustomEvent=class{};globalThis.URL=class {constructor(s,base){const m=/^(https?:\\/\\/[^/]+)?([^?#]*)(\\?[^#]*)?(#.*)?$/.exec(s);if(!m)throw Error(\"bad URL \"+s);this.origin=m[1]||\"https://localhost\";this.pathname=m[2]?.startsWith(\"/\")?m[2]:\"/\"+(m[2]||\"\");this.search=m[3]||\"\";this.hash=m[4]||\"\";this.href=this.origin+this.pathname+this.search+this.hash}};globalThis.Event=class{};globalThis.Node=class{};globalThis.NodeList=class{};globalThis.DOMTokenList=class{};globalThis.HTMLCollection=class{};globalThis.File=class{};globalThis.Blob=class{};globalThis.Worker=class{};globalThis.$B=globalThis.__BRYTHON__;globalThis.queueMicrotask=(f)=>Promise.resolve().then(f);globalThis.name='';";
  // Brython's fallback encoder serializes astral characters as two surrogate sequences.
  // Provide strict UTF-8 on hosts without the standard text codecs.
  if (!globalThis.TextEncoder) {
    globalThis.TextEncoder = class {
      encode(input) {
        return Uint8Array.from(unescape(encodeURIComponent(input)), c => c.charCodeAt(0));
      }
    };
  }
  if (!globalThis.TextDecoder) {
    globalThis.TextDecoder = class {
      constructor(label = "utf-8") {
        if (!["utf-8", "utf_8", "utf8"].includes(label.toLowerCase()))
          throw new RangeError("Only UTF-8 is supported");
      }
      decode(data) {
        const bytes = data instanceof Uint8Array ? data : new Uint8Array(data);
        let raw = "";
        for (const byte of bytes) raw += String.fromCharCode(byte);
        return decodeURIComponent(escape(raw));
      }
    };
  }
  const B = new Function(host + core + "\n" + standardLibrary + "\nreturn __BRYTHON__")();
  B.script_path = "https://localhost/driver";
  B.curdir = "https://localhost/";
  // ipaddress is imported by pathlib, which the stock command-line wrapper imports. The keyword form
  // avoids Brython's inconsistent handling of a second positional argument to int in this module.
  const ip = B.VFS.ipaddress[1];
  if (!ip.includes("int(hextet_str,16)")) throw Error("unexpected pinned Python standard library");
  B.VFS.ipaddress[1] = ip.replace("int(hextet_str,16)", "int(hextet_str,base=16)");
  const quote = JSON.stringify;
  const lines = [
    planner,
    "_checked_source=" + quote(planner) + ".encode()",
    "assert git_blob(_checked_source) == " + quote(plannerOid),
    "assert bool(SLUG.fullmatch('w9061617-687-analytic-extract'))",
    "assert not SLUG.fullmatch('w9061617--invalid')",
    "assert b'abc'.startswith((b'x', b'ab')) and not b'abc'.startswith((b'xa', b'y'))",
    "assert json.loads(b'{}') == {}",
    "assert list('𝕳'.encode()) == [240,157,149,179] and bytes([240,157,149,179]).decode() == '𝕳'",
    "assert hashlib.sha1(b'hello').hexdigest() == 'aaf4c61ddcc5e8a2dabede0f3b482cd9aea9434d'",
    "_state=" + quote(state.content) + ".encode()",
    "_action=json.loads(" + quote(quote(action)) + ")"
  ];
  let extra = "";
  if (legacy) {
    lines.push("_legacy=" + quote(legacy.content) + ".encode()");
    extra = ", legacy_raw=_legacy, legacy_head=" + quote(legacy.head) + ", legacy_blob=" + quote(legacy.blob);
  }
  lines.push("_result=plan(_state, _action, " + quote(state.head) + ", " + quote(state.blob) + extra + ")");
  lines.push("_payload=json.dumps(_result,ensure_ascii=False)");
  const result = eval(B.python_to_js(lines.join("\n"), "fleet_planner"));
  return JSON.parse(result._payload);
})
