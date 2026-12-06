/** Construct checkable 4/8-cycle certificates for every mark position through order eighteen. */
import {createHash} from "node:crypto";
import {mkdirSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function boundedRingRows(order, marks) {
  const ringLength = 16;
  const oldLabel = [...marks,...Array.from({length:order},(_,i)=>i).filter(i=>!marks.includes(i))];
  const vertex = Array.from({length:order},(_,i)=>oldLabel.indexOf(i));
  const ring=Array.from({length:ringLength},(_,i)=>[vertex[i],vertex[(i+1)%ringLength]]);
  const neighbors=new Int32Array(order), universe=(1<<order)-1;
  const toggle=(u,v)=>{neighbors[u]^=1<<v;neighbors[v]^=1<<u};
  for(const [u,v] of ring)toggle(u,v);
  const initial=neighbors.slice(), lowest=bits=>31-Math.clz32(bits&-bits);
  const labels=bits=>{const a=[];for(;bits;bits&=bits-1)a.push(lowest(bits));return a};
  const pop=bits=>{bits-=bits>>>1&0x55555555;bits=(bits&0x33333333)+(bits>>>2&0x33333333);return ((bits+(bits>>>4)&0x0f0f0f0f)*0x01010101)>>>24};
  function witnesses(root, candidates) {
    const certificates = Array(order).fill(0);
    let remaining = candidates;
    function walk(u, seen, code, left) {
      let next=neighbors[u]&~seen;
      if(left===1){
        next &= remaining;
        for(;next;next&=next-1){const v=lowest(next);certificates[v]=code*32+v+1;remaining &= ~(1<<v)}
        return;
      }
      for(;next && remaining;next&=next-1){const v=lowest(next);walk(v,seen|(1<<v),code*32+v+1,left-1)}
    }
    walk(root,1<<root,root+1,3);
    if(remaining)walk(root,1<<root,root+1,7);
    return {certificates,remaining};
  }
  const known=new Map(),rows=[];
  function visit() {
    const key=neighbors.join(",");
    if(known.has(key))return known.get(key);
    let selected=-1,seen=0,cert=null,best=Infinity;
    for(let u=0;u<order;u++) {
      const quota=u<2?2:3, fixed=neighbors[u], degree=pop(fixed);
      if(degree>=quota)continue;
      const found=witnesses(u,universe&~(fixed|(1<<u)));
      const slack=pop(found.remaining) + degree - quota;
      if(slack>=best)continue;
      selected=u;best=slack;seen=fixed;cert=found.certificates;
      let extra=found.remaining;
      for(let j=degree;j<quota-1 && extra;j++){seen|=extra&-extra;extra&=extra-1}
      if(best<0)break;
    }
    if(selected<0)throw Error("a positive-edge graph reaches all required degrees: "+key);
    const actions=Array(order).fill(0);
    for(let j=0;j<order;j++){
      if(j===selected || (seen&(1<<j)))continue;
      if(cert[j])actions[j]=-cert[j];
      else {toggle(selected,j);actions[j]=visit()+1;toggle(selected,j)}
    }
    const chords=[];
    for(let i=0;i<order;i++)for(const j of labels(neighbors[i]&~initial[i]))if(i<j)chords.push(i*order+j);
    const row=rows.length;rows.push({pivot:selected,seen,chords,actions});known.set(key,row);return row;
  }
  const root=visit();
  return {order,marks,ring,rows,root};
}

function auditBoundedRing(c) {
  const {order,marks,ring,rows,root}=c;
  const key=(u,v)=>Math.min(u,v)*order+Math.max(u,v);
  const base=new Set(ring.map(([u,v])=>key(u,v)));
  if(base.size!==16||rows[root].chords.length!==0||root!==rows.length-1)throw Error("invalid ring root");
  const label=[...marks,...Array.from({length:order},(_,i)=>i).filter(i=>!marks.includes(i))];
  for(let i=0;i<16;i++)if(!base.has(key(label.indexOf(i),label.indexOf((i+1)%16))))throw Error("ring disagrees with marks");
  const counters={order,marks,rows:rows.length,extensions:0,cycles4:0,cycles8:0,previous:0};
  for(let i=0;i<rows.length;i++){
    const r=rows[i],u=r.pivot,seen=Array.from({length:order},(_,j)=>j).filter(j=>r.seen&(1<<j));
    if(u<0||u>=order||seen.length>=(u<2?2:3)||r.actions.length!==order)throw Error("quota or width");
    const present=new Set([...base,...r.chords]);
    for(let v=0;v<order;v++){
      if(v===u||seen.includes(v))continue;
      const code=r.actions[v],next=key(u,v),has=e=>e===next||present.has(e);
      counters.extensions++;
      if(code>0){
        const previous=code-1;
        if(previous>=i||!rows[previous].chords.every(has))throw Error("earlier edge set");
        counters.previous++;
      }else if(code<0){
        const digits=[];let packed=BigInt(-code);
        while(packed>0n){digits.unshift(Number(packed & 31n)-1);packed >>= 5n}
        if(![4,8].includes(digits.length)||digits[0]!==u||digits.at(-1)!==v||new Set(digits).size!==digits.length||
            digits.some(j=>j<0||j>=order))throw Error("cycle order");
        for(let j=0;j<digits.length;j++)if(!has(key(digits[j],digits[(j+1)%digits.length])))throw Error("missing cycle edge");
        counters["cycles"+digits.length]++;
      }else throw Error("missing continuation");
    }
  }
  return counters;
}

const directory=process.argv[2];
const selected=process.argv[3];
if (directory) mkdirSync(directory,{recursive:true});
const reports=[];
for (let n=16; n<=18; n++) {
  const pairs=Array.from({length:8},(_,i)=>[0,i+1]);
  if (n>=17) pairs.push([0,16]);
  if (n>=18) pairs.push([16,17]);
  for (const marks of pairs) {
    if (selected && [n,...marks].join("-")!==selected) continue;
    const certificate=boundedRingRows(n,marks);
    const raw=JSON.stringify(certificate);
    const stats=auditBoundedRing(certificate);
    stats.certificate_sha256=createHash("sha256").update(raw).digest("hex");
    if (directory) writeFileSync(join(directory,[n,...marks].join("-")+".json"),raw);
    reports.push(stats);
  }
}
if (selected && reports.length!==1) throw Error("no registered marking matches "+selected);
process.stdout.write(JSON.stringify(reports,null,2)+"\n");
