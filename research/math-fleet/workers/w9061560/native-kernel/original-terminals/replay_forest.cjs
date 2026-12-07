/* Recheck the complete Green P110 finite certificate with 512-bit spaced boards.
   node replay_forest.cjs PARTITION [FIRST_PROFILE LAST_PROFILE]
   This is an ordinary finite replay. Its receipt records the exact input blob IDs.
*/
"use strict";

const makeLaneOps = ((laneCount) => {
  const B = 512n, cellMask = (1n << 218n) - 1n;
  const units = ((1n << (B*BigInt(laneCount))) - 1n) / ((1n << B) - 1n);
  const M = units * cellMask, guards = units << 218n;
  const right = (value, amount) => (value >> amount) & M;
  const left = (value, amount) => (value << amount) & M;

  function force15(d, b) {
    const d2 = 2n*d, d4 = 4n*d, d6 = 6n*d, d7 = 7n*d, d8 = 8n*d;
    const b2 = b & right(b,d);
    const b3 = b2 & right(b,d2);
    const b4 = b2 & right(b2,d2);
    const b7 = b4 & right(b3,d4);
    const b8 = b4 & right(b4,d4);
    const st15 = right(right(M,d6),d8);
    const st7 = st15 & right(b8,d7);
    const st8 = left(st15 & b7,d7);
    const st4 = (st8 & right(b4,d4)) | left(st8 & b4,d4) | (st7 & right(b3,d4));
    const st3 = left(st7 & b4,d4);
    const st2 = (st4 & right(b2,d2)) | left(st4 & b2,d2);
    const f2 = (st2 & right(b,d)) | left(st2 & b,d);
    const f3 = (st3 & right(b,d) & right(b,d2)) |
      left(st3 & b & right(b,d2),d) | left(st3 & b & right(b,d),d2);
    return f2 | f3;
  }

  function two15(u, b, d) {
    const d2 = 2n*d, d4 = 4n*d, d6 = 6n*d, d8 = 8n*d;
    const b2 = b & right(b,d);
    const b3 = b2 & right(b,d2);
    const b4 = b2 & right(b2,d2);
    const b7 = b4 & right(b3,d4);
    const b8 = b4 & right(b4,d4);
    const u1 = (u & right(b,d)) | (b & right(u,d));
    const u2 = (u1 & right(b2,d2)) | (b2 & right(u1,d2));
    const u3 = (u1 & right(b,d2)) | (b2 & right(u,d2));
    const u4 = (u2 & right(b4,d4)) | (b4 & right(u2,d4));
    const u7 = (u2 & right(b3,d4)) | (b4 & right(u3,d4));
    const t1 = u & right(u,d);
    const t2 = (t1 & right(b2,d2)) | (b2 & right(t1,d2)) | (u1 & right(u1,d2));
    const t3 = (t1 & right(b,d2)) | (u1 & right(u,d2));
    const t4 = (t2 & right(b4,d4)) | (b4 & right(t2,d4)) | (u2 & right(u2,d4));
    const t7 = (t2 & right(b3,d4)) | (b4 & right(t3,d4)) | (u2 & right(u3,d4));
    const r2 = (t4 & right(b7,d8)) | (b8 & right(t7,d8)) | (u4 & right(u7,d8));
    const m1 = r2 | left(r2,d);
    const m2 = m1 | left(m1,d2);
    const m4 = m2 | left(m2,d4);
    const m7 = m2 | left(m1,d4) | left(r2,d6);
    const m8 = m4 | left(m4,d4);
    return u & (m8 | left(m7,d8));
  }

  function step(red, blue) {
    let nextBlue = blue;
    for (let difference = 1; difference <= 108; difference++) {
      const d = BigInt(difference), d2 = 2n*d;
      nextBlue |= (right(red,d) & right(red,d2)) |
        left(red & right(red,d2),d) | left(red & right(red,d),d2);
    }
    nextBlue &= M;
    let nextRed = red;
    for (let difference = 1; difference <= 15; difference++) {
      nextRed |= force15(BigInt(difference),nextBlue);
    }
    return [nextRed & M,nextBlue];
  }

  function pick(red,blue) {
    const unknown = M & (M ^ red) & (M ^ blue);
    let pool = 0n;
    for (let difference = 1; difference <= 15; difference++) {
      pool |= two15(unknown,blue,BigInt(difference));
    }
    const hasPair = ((pool + M) >> 218n) & units;
    const selected = pool | (unknown & ((units - hasPair) * cellMask));
    return selected & (guards - selected);
  }
  return {M,force15,two15,step,pick};
});
const bulkReplay = (function bulkReplay(leafInputs,makeLaneOps,windowWidth) {
  const cellMask=(1n<<218n)-1n;
  const cache=new Map();
  const ops=n=>{if(!cache.has(n))cache.set(n,makeLaneOps(n));return cache.get(n)};
  const histogram=Array(7).fill(0), liveByPhase=[], leaves=leafInputs.length;
  const lastPhase=new Uint8Array(leaves);
  let prop=0,sel=0;
  function round(inputs,nRounds,phase,choose) {
    const out=[];
    for(let start=0;start<inputs.length;start+=windowWidth){
      const batch=inputs.slice(start,start+windowWidth),n=batch.length;
      let r=0n,b=0n;for(let i=n-1;i>=0;i--){r=(r<<512n)|batch[i][0];b=(b<<512n)|batch[i][1];}
      const kernel=ops(n);
      for(let k=0;k<nRounds;k++){[r,b]=kernel.step(r,b);prop+=n;}
      let p=choose?kernel.pick(r,b):0n;
      for(let i=0;i<n;i++){
        const rr=r&cellMask,bb=b&cellMask;
        if((rr&bb)===0n){
          const id=batch[i][2];
          if(choose){const v=p&cellMask;out.push([rr|v,bb,id],[rr,bb|v,id]);sel++;}
          else out.push([rr,bb,id]);
        }
        r>>=512n;b>>=512n;p>>=512n;
      }
    }
    return out;
  }
  let active=leafInputs.map((a,i)=>[a[0],a[1],i]);
  for(let phase=0;phase<=6;phase++){
    for(const row of active)lastPhase[row[2]]=phase;
    active=round(active,phase===0?4:phase===6?7:2,phase,phase<6);
    liveByPhase.push(phase<6?active.length/2:active.length);
  }
  for(const i of lastPhase)histogram[i]++;
  return {leaves,open:active.length,first_open:active.slice(0,2).map(row=>[row[0].toString(16),row[1].toString(16),row[2]]),histogram,liveByPhase,propagation_calls:prop,selection_calls:sel,lastPhase};
});
function ensure(ok, message) {
  if (!ok) throw new Error(message);
}

function parseSourceTree(source, index) {
  const proof = new RegExp('private theorem closed' + index + '\\b[^\\n]*:=\\s*([\\s\\S]*?)\\nprivate ').exec(source);
  ensure(proof, "Missing closed" + index);
  const tokenPattern = /0x[0-9a-f]+|[0-9]+|br|chunk|[()]/g;
  ensure(proof[1].replace(tokenPattern, "").trim() === "", "Unexpected proof syntax");
  const tokens = proof[1].match(tokenPattern);
  let position = 0;
  const leaf = () => ({ point: 255, size: 1, height: 0 });

  function branch(point, left, right) {
    ensure(point < 218, "Branch point outside the board");
    return { point, left, right, size: left.size + right.size,
             height: 1 + Math.max(left.height, right.height) };
  }

  function decodeCollect(code, height) {
    if ((code & 1n) === 0n) return [leaf(), code >> 1n];
    ensure(height > 0, "Insufficient collect height");
    const point = Number((code >> 1n) & 255n);
    const [left, tail] = decodeCollect(code >> 9n, height - 1);
    const [right, rest] = decodeCollect(tail, height - 1);
    return [branch(point, left, right), rest];
  }

  function decodePacket(tape, fuel) {
    ensure(fuel > 0, "Insufficient packet fuel");
    if (tape & 1n) {
      const point = Number((tape >> 1n) & 255n);
      const [left, tail] = decodePacket(tape >> 9n, fuel - 1);
      const [right, rest] = decodePacket(tail, fuel - 1);
      return [branch(point, left, right), rest];
    }
    const exponent = Number((tape >> 1n) & 7n);
    const height = Number((tape >> 4n) & 31n);
    const width = Number((tape >> 9n) & 2047n);
    const code = (tape >> 20n) & ((1n << BigInt(width)) - 1n);
    const [tree, tail] = decodeCollect(code, height);
    ensure(tail === 0n && tree.size <= 2 ** exponent, "Invalid terminal block");
    return [tree, tape >> BigInt(20 + width)];
  }

  function parseExpression() {
    ensure(tokens[position++] === "(", "Missing opening parenthesis");
    const constructor = tokens[position++];
    let tree;
    if (constructor === "br") {
      const point = Number(tokens[position++]);
      tree = branch(point, parseExpression(), parseExpression());
    } else {
      ensure(constructor === "chunk", "Unexpected proof constructor");
      const fuel = Number(tokens[position++]);
      const tape = BigInt(tokens[position++]);
      let tail;
      [tree, tail] = decodePacket(tape, fuel);
      ensure(tail === 0n, "Unconsumed packet tape");
    }
    ensure(tokens[position++] === ")", "Missing closing parenthesis");
    return tree;
  }

  const tree = parseExpression();
  ensure(position === tokens.length, "Unconsumed proof expression");
  const red = new RegExp('(?:private )?def red' + index + ' : Nat := (0x[0-9a-f]+)').exec(source);
  const blue = new RegExp('(?:private )?def blue' + index + ' : Nat := (0x[0-9a-f]+)').exec(source);
  ensure(red && blue, "Missing original seed masks");
  return { tree, red: BigInt(red[1]), blue: BigInt(blue[1]) };
}

function collectedLeaves(tree, red, blue) {
  const output = [];
  function visit(node, r, b) {
    if (node.point === 255) {
      output.push([r, b]);
      return;
    }
    const point = 1n << BigInt(node.point);
    visit(node.left, r | point, b);
    visit(node.right, r, b | point);
  }
  visit(tree, red, blue);
  ensure(output.length === tree.size, "Wrong leaf count");
  return output;
}


const fixedSources = {
  "H1": "a61d19d6e183b2cb7f3edfce18b7bf60e80e2e4b",
  "H2": "5c3a50dde27f299b33d47486f472affe1c3ed9ed",
  "H3": "3fad193facd5772089fb5b3c594311c0370a845c",
  "H4": "6314d39c4b26f5d8978b5654046f06e3876430f0"
};
const labels = [["H1",0],["H2",0],["H1",1],["H2",1],["H3",0],["H4",0],["H3",1],["H4",1],["H4",2],["H3",2],["H4",3],["H3",3],["H3",4],["H3",5],["H3",6]];
function runProfile(source,profile) {
  const [role,index] = labels[profile];
  const {tree,red,blue} = parseSourceTree(source,index);
  const q = 56 + 2*profile;
  const fixedRed = (1n<<108n)|(1n<<110n);
  const fixedBlue = (1n<<97n)|(1n<<103n)|(1n<<109n)|(1n<<217n);
  let tail = 0n;
  for(let j=0;j<profile;j++) tail |= 1n<<BigInt(56+2*j);
  ensure(red===(profile===14?fixedRed:fixedRed|(1n<<BigInt(q))),"Unexpected red seed");
  ensure(blue===(fixedBlue|tail),"Unexpected blue seed");
  const leaves = collectedLeaves(tree,red,blue);
  const histogram = Array(7).fill(0), liveByPhase = Array(7).fill(0);
  let propagation_calls = 0, selection_calls = 0;
  // Keep the temporary set of live color assignments bounded across profile sizes.
  for(let start=0;start<leaves.length;start+=1024) {
    const result = bulkReplay(leaves.slice(start,start+1024),makeLaneOps,64);
    ensure(result.open===0, "Unresolved P110 profile "+profile+" near leaf "+start);
    for(let j=0;j<7;j++){
      histogram[j]+=result.histogram[j];liveByPhase[j]+=result.liveByPhase[j];
    }
    propagation_calls+=result.propagation_calls;selection_calls+=result.selection_calls;
  }
  return {profile,role,source_blob:fixedSources[role],closed_declaration:"closed"+index,
    original_red:"0x"+red.toString(16),original_blue:"0x"+blue.toString(16),
    tree_height:tree.height,leaves:leaves.length,open:0,histogram,liveByPhase,
    propagation_calls,selection_calls};
}
if (typeof module!=="undefined" && require.main===module) {
  const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
  const root=process.argv[2],first=Number(process.argv[3]||0),last=Number(process.argv[4]||14);
  ensure(Number.isInteger(first)&&first>=0&&Number.isInteger(last)&&last<15&&last>=first,
    "Need a nonempty profile interval in 0..14");
  const sources={};
  const problem="Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4";
  for(const role of Object.keys(fixedSources)) {
    const bytes=fs.readFileSync(path.join(root,"proofs",problem+".R1."+role+".lean"));
    const hash=crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0"))
      .update(bytes).digest("hex");
    ensure(hash===fixedSources[role],"Incorrect "+role+" input source");
    sources[role]=bytes.toString("utf8");
  }
  for(let i=first;i<=last;i++) console.log(JSON.stringify(runProfile(sources[labels[i][0]],i)));
}
