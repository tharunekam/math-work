import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join,resolve} from "node:path";
import {createHash} from "node:crypto";

const EXPECTED = {
  "5": {
    "sha256": "c995af33c867fd474a3e38f3d4f2d794162078aca583ec9712f1449475a98bbe",
    "git_blob": "86d6e2c5a957f03548cbfd4694291a009e559aaa",
    "bytes": 12575
  },
  "8": {
    "sha256": "014ba566da63d178b842a6fa9bb9f75a008c5d8d171eb9ef966bd56fe79ee494",
    "git_blob": "17876c0efbf163e1a2ae51c6755fa712d09737bf",
    "bytes": 124637
  },
  "9": {
    "sha256": "00bf74c707c98751c63a72e49f67c519de3e5da7e788d91c8297e2199dd7e0f3",
    "git_blob": "06377a9d8e0aebeafd0b8967fc126dae40808f46",
    "bytes": 328678
  },
  "10": {
    "sha256": "b63a97f31dc07d1bf881a9c182725c946d82bb4dae5f6b4a7854fb9e9a15b0c6",
    "git_blob": "d4fbb353981a461116d437c03fdb9fd74e95b014",
    "bytes": 711679
  }
};
const CORE_BLOB = "5272d37a673f4d6f4730b0b3f2914103b239ec8a";
const sha256Text = text => createHash("sha256").update(text,"utf8").digest("hex");
const gitBlob = text => {
  const data = Buffer.from(text,"utf8");
  return createHash("sha1").update(Buffer.from("blob " + data.length + "\0")).update(data).digest("hex");
};

function parseCertificate(text) {
  const tokens = text.match(/\.bands|\.cut|\.residue|[0-9]+|[\[\](),]/g) || [];
  if (tokens.join("") !== text.replace(/\s/g, "")) throw Error("unsupported certificate syntax");
  let index = 0;
  function take(expected) {
    const token = tokens[index++];
    if (expected !== undefined && token !== expected) throw Error("expected " + expected + ", found " + token);
    return token;
  }
  function natural() {
    const token = take();
    if (!/^[0-9]+$/.test(token || "")) throw Error("expected a natural number");
    const value = Number(token);
    if (!Number.isSafeInteger(value)) throw Error("integer exceeds exact parser range");
    return value;
  }
  function list(element) {
    take("[");
    const out = [];
    if (tokens[index] !== "]") {
      out.push(element());
      while (tokens[index] === ",") { take(","); out.push(element()); }
    }
    take("]");
    return out;
  }
  function node() {
    const kind = take();
    if (kind === ".bands") return {b: list(() => {
      take("("); const lo = natural(); take(","); const hi = natural();
      take(","); const count = natural(); take(")"); return [lo,hi,count];
    })};
    if (kind === ".cut") {
      const c = natural();
      take("("); const l = node(); take(")");
      take("("); const r = node(); take(")");
      return {c,l,r};
    }
    if (kind === ".residue") return {p:natural(), a:list(node)};
    throw Error("invalid certificate constructor " + kind);
  }
  const result = node();
  if (index !== tokens.length) throw Error("unconsumed certificate token");
  return result;
}

function certificateText(node) {
  if (node.b) return ".bands [" + node.b.map(band => "(" + band.join(",") + ")").join(",") + "]";
  if (node.c !== undefined) return ".cut " + node.c + " (" + certificateText(node.l) + ") (" + certificateText(node.r) + ")";
  return ".residue " + node.p + " [" + node.a.map(certificateText).join(",") + "]";
}

function measureCertificate(row) {
  const metadata = new Map();
  function walk(node, domain) {
    let sites = 0, height = 1;
    if (node.b) {
      let cursor = 0, floor = 0;
      for (const [lo,hi,count] of node.b) {
        if (lo < floor || lo > hi || hi > lo + row.diameter) throw Error("invalid band");
        const band = domain.slice(cursor,cursor+count);
        if (band.length !== count || band.some(n => n < lo || n > hi)) throw Error("invalid band coverage");
        cursor += count; floor = hi + row.gap + 1;
      }
      if (cursor !== domain.length) throw Error("incomplete final band");
      sites = domain.length;
    } else if (node.c !== undefined) {
      if (domain.some(n => n > node.c && n <= node.c + row.gap)) throw Error("invalid separating cut");
      const left = walk(node.l,domain.filter(n => n <= node.c));
      const right = walk(node.r,domain.filter(n => n > node.c));
      sites = left.sites + right.sites;
      height += Math.max(left.height,right.height);
    } else {
      if (!row.primes.includes(node.p) || node.a.length !== node.p) throw Error("invalid residue split");
      for (let r=0;r<node.p;r++) {
        const child = walk(node.a[r],domain.filter(n => n % node.p !== r));
        sites += child.sites; height = Math.max(height,1+child.height);
      }
    }
    const result = {sites,height,points:domain.length};
    metadata.set(node,result);
    return result;
  }
  const root = walk(row.cert,row.support);
  return {metadata,root};
}

function sliceCertificate(source, gap, limit) {
  const namespace = "Fleet687.Component.Case" + gap;
  const certMarker = "private def cert : Certificate := ";
  const certificateStart = source.indexOf(certMarker);
  const certificateEnd = source.indexOf("\n", certificateStart);
  if (certificateStart < 0 || certificateEnd < 0) throw Error("missing original certificate");
  const certText = source.slice(certificateStart + certMarker.length, certificateEnd);
  const cert = parseCertificate(certText);
  if (certificateText(cert) !== certText) throw Error("certificate parse/render mismatch");
  const numberList = name => {
    const match = source.match(new RegExp("def " + name + " : List Nat := \\[([0-9,]+)\\]"));
    if (!match) throw Error("missing exact " + name);
    return match[1].split(",").map(Number);
  };
  const domainMatch = source.match(/def support : List Nat := \(\(List.range ([0-9]+)\).map \(fun i => ([0-9]+)\+i\)\).filter/);
  const theoremMatch = source.match(/theorem upper_in_normalized_period : Bounded primes ([0-9]+) ([0-9]+) support :=/);
  if (!domainMatch || !theoremMatch || Number(theoremMatch[1]) !== gap) throw Error("original signature mismatch");
  const row = {gap, diameter:Number(theoremMatch[2]), period:Number(domainMatch[1]), origin:Number(domainMatch[2]),
    wheel:numberList("wheel"),primes:numberList("primes"),cert,support:[]};
  for(let n=row.origin;n<row.origin+row.period;n++) if(row.wheel.every(p=>n%p!==0)) row.support.push(n);
  const {metadata,root} = measureCertificate(row);
  const nodes=[], frontier=[], internal=[];
  function retain(node,parent,edge) {
    const id=nodes.length;
    const record={id,parent,edge,certificate:node,...metadata.get(node)};
    nodes.push(record);
    if (record.sites <= limit || node.b) {record.frontier=true;frontier.push(record);}
    else {
      internal.push(record);
      if(node.c !== undefined) record.children=[
        retain(node.l,id,{cut:node.c,left:true}),
        retain(node.r,id,{cut:node.c,left:false})
      ];
      else record.children=node.a.map((child,residue)=>retain(child,id,{prime:node.p,residue}));
    }
    return id;
  }
  retain(cert,null,null);
  const dataName="Case"+gap+"Data";
  const dataLines=[source.slice(0,certificateStart).trimEnd(),"","def domain0 : List Nat := support"];
  for(const node of nodes.slice(1)) {
    const e=node.edge;
    const filter=e.cut!==undefined
      ? "decide ("+(e.left?"n ≤ "+e.cut:e.cut+" < n")+")"
      : "n % "+e.prime+" != "+e.residue;
    dataLines.push("def domain"+node.id+" : List Nat := domain"+node.parent+".filter (fun n => "+filter+")");
  }
  dataLines.push("","end "+namespace,"");
  const files={[dataName+".lean"]:dataLines.join("\n")};
  const groups=[];let current=[],weight=0;
  for(const node of frontier) {
    if(current.length && (weight+node.sites>200000 || current.length>=64)){
      groups.push(current);current=[];weight=0;
    }
    current.push(node);weight+=node.sites;
  }
  if(current.length)groups.push(current);
  const manifest=[];
  for(let group=0;group<groups.length;group++) {
    const name="Case"+gap+"Part"+String(group).padStart(3,"0");
    const lines=["import "+dataName,"","namespace "+namespace,"open Fleet687.Component",
      "set_option maxRecDepth 1000000","set_option maxHeartbeats 0",""];
    for(const node of groups[group]) {
      lines.push("private def cert"+node.id+" : Certificate := "+certificateText(node.certificate),
        "theorem bounded"+node.id+" : Bounded primes "+gap+" "+row.diameter+" domain"+node.id+" :=",
        "  sound (cert := cert"+node.id+") (fuel := "+node.height+") (by decide +kernel)",
        "#print axioms bounded"+node.id,"");
    }
    lines.push("end "+namespace,"");
    files[name+".lean"]=lines.join("\n");
    manifest.push({module:name,terminal_sites:groups[group].reduce((s,n)=>s+n.sites,0),
      frontier_nodes:groups[group].map(n=>n.id),declarations:groups[group].map(n=>namespace+".bounded"+n.id)});
  }
  const joinLines=manifest.map(p=>"import "+p.module);
  joinLines.push("","namespace "+namespace,"open Fleet687.Component",
    "set_option maxRecDepth 1000000","set_option maxHeartbeats 0","");
  for(const node of internal.slice().reverse()) {
    joinLines.push("private theorem bounded"+node.id+" : Bounded primes "+gap+" "+row.diameter+" domain"+node.id+" := by");
    if(node.certificate.c !== undefined) {
      const cut=node.certificate.c;
      joinLines.push("  apply bounded_cut (cut := "+cut+")",
        "  · have checked : domain"+node.id+".all (fun n => decide (n ≤ "+cut+" ∨ "+cut+"+"+gap+" < n)) = true := by",
        "      decide +kernel",
        "    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)",
        "  · exact bounded"+node.children[0],
        "  · exact bounded"+node.children[1],"");
    } else {
      const prime=node.certificate.p;
      let cases="(fun impossible => Fin.elim0 impossible)";
      for(const child of node.children.slice().reverse()) cases="(Fin.cases bounded"+child+" "+cases+")";
      joinLines.push("  exact bounded_residues (p := "+prime+") (by decide +kernel) "+cases,"");
    }
  }
  joinLines.push("theorem upper_in_normalized_period : Bounded primes "+gap+" "+row.diameter+" support :=",
    "  bounded0","");
  const suffix=source.slice(source.indexOf("private def tail : List Nat := "));
  if (!suffix.endsWith("end "+namespace+"\n")) throw Error("original suffix boundary mismatch");
  joinLines.push(suffix);
  files["Case"+gap+".lean"]=joinLines.join("\n");
  const declaredParts=manifest.flatMap(m=>m.frontier_nodes);
  if(new Set(declaredParts).size!==frontier.length || declaredParts.length!==frontier.length) throw Error("part coverage mismatch");
  if(frontier.reduce((s,n)=>s+n.sites,0)!==root.sites) throw Error("terminal domain coverage mismatch");
  return {files,manifest:{gap,diameter:row.diameter,limit,root,frontier_nodes:frontier.length,
    internal_nodes:internal.length,maximum_frontier_sites:Math.max(...frontier.map(n=>n.sites)),
    parts:manifest,source_suffix_sha256:sha256Text(suffix),source_sha256:sha256Text(source),
    nodes:nodes.map(({id,parent,edge,sites,height,points,frontier,children})=>({id,parent,edge,sites,height,points,frontier:!!frontier,children}))}};
}

const [sourceArg,outputArg] = process.argv.slice(2);
if (!sourceArg || !outputArg || process.argv.length !== 4) throw Error("usage: node generate.mjs KERNEL_DIRECTORY OUTPUT_DIRECTORY");
const sourceRoot = resolve(sourceArg), outputRoot = resolve(outputArg);
if (sourceRoot === outputRoot) throw Error("use a separate generated output directory");
const core = readFileSync(join(sourceRoot,"Component.lean"),"utf8");
if (gitBlob(core) !== CORE_BLOB) throw Error("accepted core source differs");
const report = {format:1,core_blob:CORE_BLOB,cases:[]};
for (const gap of [5,8,9,10]) {
  const source = readFileSync(join(sourceRoot,"generated","Case"+gap+".lean"),"utf8");
  const expected = EXPECTED[gap];
  if (sha256Text(source) !== expected.sha256 || gitBlob(source) !== expected.git_blob ||
      Buffer.byteLength(source,"utf8") !== expected.bytes) throw Error("original Case"+gap+" differs");
  const result = sliceCertificate(source,gap,gap===5 ? 10000 : 200000);
  const directory = join(outputRoot,"case"+gap);
  mkdirSync(directory,{recursive:true});
  result.manifest.files = [];
  for (const [name,text] of Object.entries(result.files)) {
    writeFileSync(join(directory,name),text,"utf8");
    result.manifest.files.push({name,bytes:Buffer.byteLength(text,"utf8"),sha256:sha256Text(text),git_blob:gitBlob(text)});
  }
  report.cases.push(result.manifest);
}
mkdirSync(outputRoot,{recursive:true});
writeFileSync(join(outputRoot,"manifest.json"),JSON.stringify(report,null,2)+"\n","utf8");
console.log(JSON.stringify({cases:report.cases.map(c=>({gap:c.gap,parts:c.parts.length,terminal_sites:c.root.sites,
  maximum_frontier_sites:c.maximum_frontier_sites,original_source_sha256:c.source_sha256})),
  manifest_sha256:sha256Text(JSON.stringify(report,null,2)+"\n")}));
