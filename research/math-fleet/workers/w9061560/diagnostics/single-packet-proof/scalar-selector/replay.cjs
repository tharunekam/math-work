"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const dir = __dirname;
const pins = JSON.parse(fs.readFileSync(path.join(dir,"inputs.json"),"utf8"));
const digest = (alg, ...parts) => {
  const h = crypto.createHash(alg);
  for (const part of parts) h.update(part);
  return h.digest("hex");
};
const git = raw => digest("sha1", "blob " + raw.length + String.fromCharCode(0), raw);
function getTwo15Program(source){
 const lines=source.slice(source.indexOf("def two15At ")).split("\n").slice(1),vars=["M","u","b","d"],ops={"Nat.land":["&",2],"Nat.lor":["|",2],shR1:[">>",3],shL1:["<<",3]};let orig=[],fast=[],raw=[],ns={right:0,left:0};
 const expression=(t,mode)=>{const tok=t.match(/\(|\)|[A-Za-z_.][A-Za-z_0-9.]*|\d+|\*/g);let i=0;
  function one(){let k=tok[i++];if(k==="("){let v=one();if(tok[i++]!==")")throw Error("Bad original parenthesis");return v;}if(ops[k]){const [op,n]=ops[k],args=[];for(let j=0;j<n;j++)args.push(one());if(n===2)return "("+args[0]+op+args[1]+")";const z="("+args[2]+op+args[1]+")";return mode==="original"?"("+z+"&"+args[0]+")":z;}if(vars.includes(k))return k;if(/^\d+$/.test(k))return k+"n";throw Error("Unknown original term "+k);}
  let v=one();if(tok[i]==="*"){i++;v="("+v+"*"+one()+")";}if(i!==tok.length)throw Error("Unparsed original arithmetic "+t);return v;
 };
 for(let line of lines){if(!line.startsWith("  "))break;line=line.trim();raw.push(line);const m=/^let (\w+) := (.*)$/.exec(line),expr=m?m[2]:line;for(const hit of expr.matchAll(/\bsh([RL])1 M/g))ns[hit[1]==="R"?"right":"left"]++;const a=expression(expr,"original"),b=expression(expr,"fast");orig.push(m?"const "+m[1]+" = "+a+";":"return "+a+";");fast.push(m?"const "+m[1]+" = "+b+";":"return "+b+";");if(m)vars.push(m[1]);}if(!orig.at(-1).startsWith("return ")||ns.left!==7||ns.right!==30)throw Error("Original scorer layout changed");return {orig:Function("M","u","b","d",orig.join("\n")),fast:Function("M","u","b","d",fast.join("\n")),ns,source:raw.join("\n")};
}

function leafArithmetic(source){
 function program(name){
  const anchor="def "+name+" ",begin=source.indexOf(anchor);if(begin<0)throw Error("Definition not found "+name);
  let statements=[],cur="";for(const l of source.slice(begin).split("\n").slice(1)){if(!/^  /.test(l))break;if(/^  \S/.test(l)){if(cur)statements.push(cur);cur=l.trim();}else cur+=" "+l.trim();}if(cur)statements.push(cur);
  let vars=["M","d","b","r","u"],lines=[];
  function expr(s){const tok=s.match(/[()]|[A-Za-z_.][A-Za-z_0-9.]*|\d+|\*/g);let i=0;
   function one(){const q=tok[i++];if(q==="("){const v=one();if(tok[i++]!==")")throw Error("Unbalanced original term: "+s);return v;}
    if(q==="Nat.lor"||q==="Nat.land")return "("+one()+(q==="Nat.lor"?"|":"&")+one()+")";
    if(q==="shR1"||q==="shL1"){const m=one(),n=one(),x=one();return "(("+x+(q==="shR1"?">>":"<<")+n+")&"+m+")";}
    if(/^\d+$/.test(q))return q+"n";if(vars.includes(q))return q;throw Error("Unsupported source "+q);}
   let v=one();if(tok[i]==="*"){i++;v="("+v+"*"+one()+")";}if(i!==tok.length)throw Error("Unparsed original: "+s);return v;
  }
  for(const s of statements){let v=/^let (\w+) := (.*)$/.exec(s);if(v){const e=expr(v[2]);vars.push(v[1]);lines.push("const "+v[1]+" = "+e+";");}else lines.push("return "+expr(s)+";");}
  if(!lines.at(-1)?.startsWith("return "))throw Error("No returned original "+name);return Function("M","d",name==="force3"?"r":"b",lines.join("\n"));
 }
 return {force3:program("force3"),force15:program("force15")};
}

function replayWrittenLeaf(source, indexes, verifyBoth, firstWideDepth = 6){
 const M=(1n<<218n)-1n, ds=Array.from({length:108},(_,i)=>BigInt(i+1)),fs=leafArithmetic(source),look=getTwo15Program(source);
 const rows=[...source.matchAll(/private theorem (segment[0-9]+_[0-9]+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\s*\(chunk (\d+) (0x[0-9a-f]+|[0-9]+)\)/g)];
 const counts={packet_nodes:0,scalar_collect_nodes:0,scalar_leaves:0,branch_selections:0,step_calls:0,true_clashes:0,stable_stops:0,finite_lane_comparisons:0},receipts=[];
 function step(r,b){
  counts.step_calls++;
  let blue=b;for(const d of ds)blue|=fs.force3(M,d,r);blue&=M;
  let red=r;for(let i=0;i<15;i++)red|=fs.force15(M,ds[i],blue);return[red&M,blue];
 }
 function clash(r,b){return (r&b&M)!==0n;}
 function rounds(n,r,b){for(let i=0;i<n;i++){if(clash(r,b))break;const [x,y]=step(r,b);if(x===r&&y===b){counts.stable_stops++;break;}r=x;b=y;}return[r,b];}
 function scalar(k,r0,b0){
  const [r,b]=rounds(k===0?7:k===firstWideDepth?4:2,r0&M,b0&M);if(clash(r,b)){counts.true_clashes++;return true;}if(k===0)return false;
  const u=M^(r|b);let pool=0n;for(let i=0;i<15;i++){const d=ds[i],fast=look.fast(M,u,b,d);if(verifyBoth){if(fast!==look.orig(M,u,b,d))throw Error("Different original and trial finite lookahead");counts.finite_lane_comparisons++;}pool|=fast;}
  const choices=pool||u,bit=(choices&(-choices))||1n;counts.branch_selections++;
  return scalar(k-1,r|bit,b)&&scalar(k-1,r,b|bit);
 }
 function collect(k,code,r,b){
  counts.scalar_collect_nodes++;
  if(k===0){counts.scalar_leaves++;return[scalar(6,r,b),code];}
  if(code&1n){const bit=1n<<((code>>1n)&255n),[ok,left]=collect(k-1,code>>9n,r|bit,b);if(!ok)return[false,left];return collect(k-1,left,r,b|bit);}
  counts.scalar_leaves++;return[scalar(6,r,b),code>>1n];
 }
 function packet(fuel,tape,r,b){
  counts.packet_nodes++;if(fuel===0)return[false,tape];
  if(tape&1n){const bit=1n<<((tape>>1n)&255n),[ok,left]=packet(fuel-1,tape>>9n,r|bit,b);if(!ok)return[false,left];return packet(fuel-1,left,r,b|bit);}
  const h=Number((tape>>4n)&31n),width=(tape>>9n)&2047n,x=tape>>20n,code=x&((1n<<width)-1n);return[collect(h+1,code,r,b)[0],x>>width];
 }
 for(const i of indexes){const row=rows[i];if(!row)throw Error("Unknown displayed packet "+i);const base={...counts},start=Date.now();const [ok,tail]=packet(Number(row[4]),BigInt(row[5]),BigInt(row[2]),BigInt(row[3]));const tally=Object.fromEntries(Object.entries(counts).map(([key,val])=>[key,val-base[key]]));receipts.push({index:i,decl:row[1],closed:ok,tail:tail.toString(16),replay_ms:Date.now()-start,...tally});if(!ok)break;}
 return{declared_packets:rows.length,counts,receipts};
}

function rewriteScalarPicker(source){
 const start=source.indexOf("def two15At "),end=source.indexOf("\ndef ",start+1);if(start<0||end<=start)throw Error("Original lookahead missing");
 const original=source.slice(start,end);let counts={right:0,left:0};
 const revised=original.replace('def two15At (M u b d : Nat) : Nat :=','def two15At (_M u b d : Nat) : Nat :=').replace(/\bsh([RL])1 M (\w+) (\w+)/g,(_,dir,dist,word)=>{const left=dir==="L";counts[left?"left":"right"]++;return `Nat.shift${left?"Left":"Right"} ${word} ${dist}`;});
 if(counts.left!==7||counts.right!==30||revised.includes("shR1")||revised.includes("shL1"))throw Error("Unexpected shift expression");
 let out=source.slice(0,start)+revised+source.slice(end);
 const a=out.indexOf("def firstPerLane "),b=out.indexOf("def ClosedState ",a);if(a<0||b<=a||!out.slice(a,b).includes("def pickMask "))throw Error("Expected original lane picker");
 const newPick=`private def scalarPick (M : Nat) (s : Nat × Nat) : Nat :=
  let unknown := Nat.xor M (Nat.land M (Nat.lor s.1 s.2))
  let pool := gatherAcc (fun d => two15At M unknown s.2 d) 15 0
  let choices := if pool = 0 then unknown else pool
  Nat.land choices (Nat.xor choices (choices - 1))
`;
 out=out.slice(0,a)+newPick+out.slice(b);
 const use="pickMask 0 (low 218) t";if(out.split(use).length!==3)throw Error("Unexpected number of single-lane selector call sites");out=out.split(use).join("scalarPick (low 218) t");
 if(/\bfirstPerLane\b|\bpickMask\b/.test(out))throw Error("Old unresolved lane symbol");return {source:out,removed_shift_clips:counts};
}

function replayScalarPicker(sources) {
  const mask = (1n << 218n) - 1n;
  const bit = Array.from({length:218}, (_, i) => 1n << BigInt(i));
  const lines = Array.from({length:16}, () => []);
  for (let d = 1; d <= 15; d++) {
    for (let a = 0; a + 14*d < 218; a++) {
      lines[d].push(Array.from({length:15}, (_, i) => a + i*d));
    }
  }
  const p = getTwo15Program(sources.H2);
  const receipt = {certificate_boards:0, random_boards:0, compared_board_distances:0, nonempty_board_distance_pools:0, positive_two_hole_progressions:0, negative_one_hole_progressions:0, negative_three_hole_progressions:0};
  function agrees(actual, expected, reason) { if (actual !== expected) throw Error(reason); }
  function checkBoard(red, blue) {
    if ((red & blue) || ((red | blue) >> 218n)) throw Error("Non-geometric input");
    const unknown = mask ^ (red | blue);
    let pool = 0n;
    for (let d = 1; d <= 15; d++) {
      const original = p.orig(mask, unknown, blue, BigInt(d));
      const simplified = p.fast(mask, unknown, blue, BigInt(d));
      agrees(original, simplified, "Selectors differ");
      let direct = 0n;
      for (const ap of lines[d]) {
        let holes = 0, selected = 0n;
        for (const j of ap) {
          if (bit[j] & red) { holes = -1; break; }
          if (bit[j] & unknown) {
            holes++;
            if (holes > 2) break;
            selected |= bit[j];
          }
        }
        if (holes === 2) direct |= selected;
      }
      agrees(original, direct, "Independent AP enumeration differs");
      pool |= original;
      receipt.compared_board_distances++;
      if (original) receipt.nonempty_board_distance_pools++;
    }
    const lowBit = x => x & (-x);
    const preferred = lowBit(pool);
    const oldChoice = preferred | (lowBit(unknown) & (mask ^ (preferred ? mask : 0n)));
    agrees(oldChoice, lowBit(pool || unknown), "Different branch coordinate");
  }
  for (const name of ["H1", "H2", "H3", "H4"]) {
    const source = sources[name];
    agrees(getTwo15Program(source).source, p.source, "Different original selector");
    const states = /private theorem segment[0-9]+_[0-9]+ : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\)/g;
    for (const match of source.matchAll(states)) {
      checkBoard(BigInt(match[1]), BigInt(match[2]));
      receipt.certificate_boards++;
    }
  }
  let seed = 2340132541;
  function random() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed >>> 0; }
  for (let t = 0; t < 600; t++) {
    let red = 0n, blue = 0n;
    for (let i = 0; i < 218; i++) {
      const a = random() % 100;
      if (a < (t % 19)+3) red |= bit[i];
      else if (a < (t % 39)+52) blue |= bit[i];
    }
    checkBoard(red, blue);
    receipt.random_boards++;
  }
  for (let d = 1; d <= 15; d++) for (const ap of lines[d]) {
    const all = ap.reduce((a,j) => a | bit[j], 0n), D = BigInt(d);
    for (let i = 0; i < 15; i++) {
      const one = bit[ap[i]];
      agrees(p.orig(mask, one, all ^ one, D), 0n, "Old one-hole case");
      agrees(p.fast(mask, one, all ^ one, D), 0n, "New one-hole case");
      receipt.negative_one_hole_progressions++;
      for (let j = i+1; j < 15; j++) {
        const two = one | bit[ap[j]];
        agrees(p.orig(mask, two, all ^ two, D), two, "Old two-hole case");
        agrees(p.fast(mask, two, all ^ two, D), two, "New two-hole case");
        receipt.positive_two_hole_progressions++;
        for (let k = j+1; k < 15; k++) {
          const three = two | bit[ap[k]];
          agrees(p.fast(mask, three, all ^ three, D), 0n, "Three-hole case");
          receipt.negative_three_hole_progressions++;
        }
      }
    }
  }
  return receipt;
}

const sources = {};
for (const [name, p] of Object.entries(pins.files)) {
  const raw = fs.readFileSync(path.join(dir, "..", name + ".lean"));
  if (git(raw) !== p.original) throw Error("Original source hash mismatch " + name);
  sources[name] = raw.toString("utf8");
  const reduced = Buffer.from(rewriteScalarPicker(sources[name]).source, "utf8");
  if (git(reduced) !== p.sha || digest("sha256", reduced) !== p.sha256 || reduced.length !== p.bytes || reduced.length > 524288) {
    throw Error("Reduced Lean source hash or size mismatch " + name);
  }
}
const args = process.argv.slice(2);
if (args[0] === "--emit" && args.length === 2 && Object.hasOwn(sources,args[1])) {
  process.stdout.write(rewriteScalarPicker(sources[args[1]]).source);
} else if (args.length === 0) {
  const result = replayScalarPicker(sources);
  if (JSON.stringify(result) !== JSON.stringify(pins.exhaustive_lookahead_cases)) throw Error("Finite selector regression");
  process.stdout.write(JSON.stringify(result) + "\n");
} else if (args[0] === "--leaf" && args.length === 2 && Object.hasOwn(sources,args[1])) {
  const name = args[1], source = sources[name];
  const count = [...source.matchAll(/private theorem segment[0-9]+_[0-9]+/g)].length;
  const result = replayWrittenLeaf(source, Array.from({length:count},(_,i)=>i), true);
  if (result.declared_packets !== count || result.receipts.length !== count || !result.receipts.every(x => x.closed && x.tail === "0")) {
    throw Error("One or more exact packet Booleans failed: " + JSON.stringify(result.receipts.at(-1)));
  }
  const expectedText = fs.readFileSync(path.join(dir,"packets.jsonl"),"utf8");
  const expectedRows = expectedText.trimEnd().split("\n").map(line => JSON.parse(line)).filter(x => x.leaf === name).map(({leaf,replay_ms,...out}) => out);
  const actualRows = result.receipts.map(({replay_ms,...out}) => out);
  if (JSON.stringify(expectedRows) !== JSON.stringify(actualRows)) throw Error("Archived per-packet arithmetic counts differ: " + name);
  process.stdout.write(JSON.stringify(result) + "\n");
} else if (args.length === 1 && args[0] === "--negative-control") {
  const wrongDepth = replayWrittenLeaf(sources.H2, [0], true, 5);
  if (wrongDepth.receipts.length !== 1 || wrongDepth.receipts[0].closed !== false) throw Error("Incorrect predecessor depth passed");
  process.stdout.write(JSON.stringify(wrongDepth.receipts[0]) + "\n");
} else {
  throw Error("Usage: node replay.cjs [--leaf H1|H2|H3|H4 | --emit H1|H2|H3|H4 | --negative-control]");
}
