#!/usr/bin/env node
// Reproduce the preflight with an immutable sparse repository view and Brython 3.13.2.
// Usage: node lint_hodge_brython.cjs UPSTREAM_CHECKOUT CANDIDATE_LEAN BRYTHON_CHECKOUT [exact|positive|negative]
// The original linter's stdout and explicit exit argument are returned as JSON.
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const [official, candidate, brython, mode = 'exact'] = process.argv.slice(2);
if (!official || !candidate || !brython || !['exact','positive','negative'].includes(mode)) throw Error('See usage.');
function checked(filename, expected) {
  const b = fs.readFileSync(filename);
  const id = crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
  if (id !== expected) throw Error(filename + ' expected ' + expected + ', found ' + id);
  return b.toString('utf8');
}
const pins = {
 'tools/lint.py': '1de1860775096b64aa201a05483e73a5b8309d61',
 'reductions/wp-hodge-conjecture.R1.lean':'cb32d038145b3bdac3941eebfd41887b6c2a8c2d',
 'reductions/wp-hodge-conjecture.R2.lean':'7b0280e074290122934c65030e3b17cc2b8d0f0d',
 'statements/wp-hodge-conjecture.lean':'3a83d9fa72d8630839eee225f00391912cac7dac',
 'data/catalog.json':'9c9b1d20803851094031450fef9edfa7c1ff393a',
 'data/extra.json':'59b2553869490d189666e27e2829ef474745ade8',
 'data/extra2.json':'f1023327246b38c6ee483d1b18d4270071dc0b2d',
 'data/placeholders.json':'c7e3a90b0b2fa2534c58799709dbd2416c98ab3a'
};
const files = Object.fromEntries(Object.entries(pins).map(([k,id])=>['/'+k,checked(path.join(official,k),id)]));
const file = '/proofs/wp-hodge-conjecture.R2.H2.lean';
const assembly = JSON.parse(fs.readFileSync(path.join(__dirname, '..', 'receipts', 'ordinary-stock-assembly.json'), 'utf8'));
if (assembly.destination !== file.slice(1) || !/^[0-9a-f]{40}$/.test(assembly.git_blob)) {
  throw Error('Invalid ordinary support assembly receipt');
}
files[file] = checked(candidate, assembly.git_blob);
if (mode !== 'exact') files[file] = 'import OMAReductions.R_wp_hodge_conjecture_R2\n\ntheorem OMA.solution : OMA.R_wp_hodge_conjecture_R2.H2 := by\n  ' + (mode==='negative'?'sorry':'exact True.intro') + '\n';
globalThis.readH2 = p => { if (!(p in files)) throw Error('Unexpected read '+p); return files[p]; };
globalThis.existsH2 = p => p in files || p === '/data/extra3.json.gz';
globalThis.lintTick = () => {};
const core=checked(path.join(brython,'www/src/brython.js'),'daa15f2f5a5da90b43776c3b5d5885af2b9feba0');
const library=checked(path.join(brython,'www/src/brython_stdlib.js'),'b288631e00a20fe32cec95f6c14eb9c8099c9f08');
// Independent Python 3.13 syntax/logic tests in a disposable JavaScript isolate.
// Supply exact Brython 3.13.2 Git blobs daa15f2f5a5da90b43776c3b5d5885af2b9feba0
// and b288631e00a20fe32cec95f6c14eb9c8099c9f08 (www/src/brython[_stdlib].js).
// This is not CPython, an OS process, a network client, or a Lean checker.
function runBrython(source, core, standardLibrary) {
  const environment = "globalThis.console={log(){},info(){},error(){},warn(){},debug(){}};globalThis.window=globalThis;globalThis.self=globalThis;globalThis.__BRYTHON__={};globalThis.addEventListener=()=>{};globalThis.removeEventListener=()=>{};globalThis.URL=class URL{constructor(s,b){s=String(s);this.href=s;this.pathname=s.replace(/^[a-z]+:\\/\\/[^/]*/,'').split(/[?#]/)[0];this.search='';this.hash='';this.origin='http://localhost';}};globalThis.Event=class Event{};globalThis.Node=class Node{};globalThis.Element=class Element{};globalThis.document={currentScript:{src:'http://localhost/brython.js'},getElementsByTagName:()=>[],querySelectorAll:()=>[],addEventListener(){}};globalThis.performance={now:()=>Date.now()};globalThis.$B=globalThis.__BRYTHON__;globalThis.crypto={getRandomValues(a){for(let i=0;i<a.length;i++){a[i]=i+1};return a}};";
  const initialize = "__BRYTHON__.script_path=\"http://localhost/cash-fixture\";__BRYTHON__.parse_options({debug:1});__BRYTHON__.curdir=\"/\";";
  const run = [
    "try {",
    "  const code = __BRYTHON__.python_to_js(source, 'sample');",
    "  return { ok: true, result: eval(code).result };",
    "} catch (error) {",
    "  let trace;",
    "  try { trace = __BRYTHON__.error_trace(error); } catch {}",
    "  return { ok: false, type: error.__class__?.__name__,",
    "    args: String(error.args), trace: typeof trace === 'string' ? trace.slice(-1600) : null };",
    "}"
  ].join("\n");
  return new Function("source", environment + core + standardLibrary + initialize + run)(source);
}

const outcome=runBrython("import io, json, os, pathlib, posixpath, sys, re\nfrom browser import window\nreads = []\ndef norm(p):\n    return posixpath.normpath(\"/\" + str(p).lstrip(\"/\"))\nclass Read:\n    def __init__(self, s):\n        self.s = s\n    def read(self):\n        v, self.s = self.s, None\n        return v\n    def __enter__(self):\n        return self\n    def __exit__(self,*args):\n        return False\ndef readfile(p, mode=\"r\", encoding=None, **kw):\n    p = norm(p)\n    if not window.existsH2(p):\n        raise FileNotFoundError(p)\n    reads.append(p)\n    s = window.readH2(p)\n    return Read(s.encode(\"utf-8\") if \"b\" in mode else s)\nclass VirtualPath:\n    def __init__(self,p): self.p=norm(p)\n    def __truediv__(self,x): return VirtualPath(posixpath.join(self.p,str(x)))\n    def __str__(self): return self.p\n    def __fspath__(self): return self.p\n    @property\n    def parent(self): return VirtualPath(posixpath.dirname(self.p))\n    def exists(self): return window.existsH2(self.p)\n    def is_dir(self): return False\n    def is_file(self): return self.exists()\n    def open(self, mode=\"r\", **kw): return readfile(self.p,mode,**kw)\nos.path.relpath=lambda p,*args: norm(p)[1:]\nos.path.abspath=norm\nos.path.exists=lambda p: window.existsH2(norm(p))\npathlib.Path=VirtualPath\n# Brython fullmatch loses its capture groups. match with a final strict anchor\n# has Python fullmatch semantics for the unflagged patterns in the stock source.\nre.fullmatch=lambda pattern, string, flags=0: re.match(\"(?:\" + pattern + r\")\\Z\",string,flags)\nsaved_search=re.search\nsearch_count=0\ndef traced_search(*args,**kwargs):\n    global search_count\n    search_count+=1\n    if search_count%25==0: window.lintTick(search_count)\n    return saved_search(*args,**kwargs)\nre.search=traced_search\nrequested_exit=None\ndef record_exit(value=0):\n    global requested_exit\n    requested_exit=value\n    raise SystemExit()\nsys.exit=record_exit\noutputs=[]\ndef capture(*args, sep=\" \", end=\"\\n\", **kwargs):\n    outputs.append(sep.join(map(str,args))+end)\nsys.argv=[\"tools/lint.py\",\"proofs/wp-hodge-conjecture.R2.H2.lean\",\"data/catalog.json\"]\nenv={\"__name__\":\"__main__\",\"__file__\":\"/tools/lint.py\",\"open\":readfile,\"print\":capture}\ntry:\n    exec(compile(window.readH2(\"/tools/lint.py\"),\"/tools/lint.py\",\"exec\"),env)\n    code=None\nexcept SystemExit as e:\n    code=requested_exit\nexcept Exception as e:\n    code=None\n    capture(type(e).__name__,str(e))\n    t=e.__traceback__\n    while t:\n        capture(t.tb_frame.f_code.co_filename,t.tb_lineno)\n        t=t.tb_next\nresult=json.dumps({\"exit_code\":code,\"stdout\":\"\".join(outputs),\"reads\":reads,\"search_calls\":search_count})\n",core,library);
process.stdout.write(JSON.stringify(outcome)+'\n');
if (!outcome.ok) process.exitCode=2;
else {const r=JSON.parse(outcome.result); process.exitCode=Number.isInteger(r.exit_code)?r.exit_code:2;}
