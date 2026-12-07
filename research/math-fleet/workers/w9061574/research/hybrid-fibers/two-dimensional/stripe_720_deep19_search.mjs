/** Search for fixed-period certificates for a secondary split on the deep source.
 * Each completed or partial leaf is written atomically to the requested output.
 * The separate Python checker authenticates the submitted prime phases.
 */
import { readFileSync, readdirSync, renameSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const PRIMARY = [2,3,5,7,11,13,17,19,23,29,31,37,59];
const PERIOD = 1145061267962677534909440000n;
const Q = 19;
const SOURCE = [804651,212400,302400,151200,302400];

function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function power(a,n,p) {
  let r=1;
  while(n){ if(n%2)r=r*a%p; a=a*a%p; n=Math.floor(n/2); }
  return r;
}
function decompose(n) {
  const factors=[];
  for (const p of PRIMARY) {
    let h=1;
    while(n%p===0){h*=p; n/=p;}
    if(h>1)factors.push([p,h]);
  }
  if(n!==1)throw Error("unknown primary factor");
  return factors;
}
function baseline(read) {
  const rows=read("stripe-720-density.json").rows;
  function add(stage) {
    rows.push(...stage.rows);
    for(const packet of stage.packets) rows.push(...packet.rows);
    for(const child of stage.children??[]) add(child);
  }
  for(const stage of read("stripe-720-closed-cells.json").extensions)add(stage);
  rows.push(...read("stripe-720-hierarchy.json").extra_rows);
  const latest=read("stripe-720-first-fresh.json");
  rows.push(...latest.extensions.map(x=>x.row));
  if(rows.length!==1431)throw Error("baseline size");
  const [k,l,B,C,D]=SOURCE, old=[];
  for(const [p,e,a,b,c]of rows) {
    const A=a*B,beta=a*C+b*D,g=gcd(e,gcd(A,beta));
    const t=((c-a*k-b*l)%e+e)%e;
    if(t%g)continue;
    const n=e/g;
    old.push(decompose(n).map(([j,s])=>[j,s,A/g%s,beta/g%s,t/g%s]));
  }
  return {rows,old,period:PERIOD};
}
function coefficients(p,h,a,b) {
  const primes=decompose(h).map(x=>x[0]);
  let g=b;
  for(let i=0;i<h&&!primes.every(r=>power(g,h/r,p)!==1);i++)g=g*a%p;
  let A=-1,B=-1,t=1;
  for(let i=0;i<h;i++){if(t===a)A=i;if(t===b)B=i;t=t*g%p;}
  if(A<0||B<0||t!==1)throw Error("character generator");
  return [A,B];
}
function enumerateSecondary(rows,secondary) {
  const ordinaryBound=5000000, bound=90000000;
  const excluded=new Set(rows.map(r=>r[0])), sieve=new Uint8Array(bound+1), out=[];
  for(let q=2;q*q<=bound;q++)if(!sieve[q])for(let n=q*q;n<=bound;n+=q)sieve[n]=1;
  const [, ,B,C,D]=SOURCE;
  function inspect(p) {
    if(sieve[p]||excluded.has(p))return;
    const n=p-1,e=Number(PERIOD%BigInt(n));
    if(power(2,e,p)!==1||power(3,e,p)!==1)return;
    const a=power(2,B%n,p),b=power(2,C%n,p)*power(3,D%n,p)%p;
    let d=gcd(e,n);
    for(const q of PRIMARY)while(d%q===0&&power(a,d/q,p)===1&&power(b,d/q,p)===1)d/=q;
    if(d<=1||d===Q)return;
    const h=d%Q===0?d/Q:d;
    const small=p<=ordinaryBound&&d<=1200;
    const primary=d%Q===0&&h<=140;
    const layered=h%secondary===0&&h/secondary<=140;
    if(small||primary||layered)out.push(recover(p));
  }
  for(let p=5;p<=ordinaryBound;p+=2)inspect(p);
  for(const q of [Q,secondary])for(let p=1+2*q*Math.ceil(ordinaryBound/(2*q));p<=bound;p+=2*q)
    if(q===Q||(p-1)%Q!==0)inspect(p);
  return out;
}
function xyTargets(old) {
  const tests=old.filter(R=>R.every(([p])=>p===Q)).flat();
  const out=[];
  for(let x=0;x<Q;x++)for(let y=0;y<Q;y++)
    if(tests.every(([,n,a,b,c])=>(a*x+b*y-c)%n!==0))out.push([x,y]);
  if(out.length!==43)throw Error("19-primary support");
  return out;
}
function qphase(dir,x,y) {return dir===null?null:dir<0?y:(x+dir*y)%Q;}
function atPoint(old,fixed,x,y) {
  const local=[];
  for(const R of old) {
    if(R.some(([q,n,a,b,c])=>q===Q&&(a*x+b*y-c)%n!==0))continue;
    local.push(R.filter(t=>t[0]!==Q));
  }
  for(const [p,h,A,B,dir,target,phase]of fixed) {
    if(qphase(dir,x,y)!==target)continue;
    local.push(decompose(h).map(([j,n])=>[j,n,A%n,B%n,phase%n]));
  }
  return local;
}
function domains(tests) {
  const ds=new Map();
  for(const q of PRIMARY) {
    if(q===Q)continue;
    const unary=tests.filter(R=>R.length===1&&R[0][0]===q).map(R=>R[0]);
    const n=Math.max(1,...unary.map(r=>r[1]));
    const pairs=new Uint32Array(n*n);let count=0;
    for(let u=0;u<n;u++)for(let v=0;v<n;v++)
      if(unary.every(([,s,a,b,c])=>(a*u+b*v-c)%s!==0))pairs[count++]=u*n+v;
    ds.set(q,[n,pairs.subarray(0,count)]);
  }
  return ds;
}
function possible(tests,ds,H) {
  if(tests.some(R=>!R.length)||[...ds.values()].some(([,D])=>!D.length))return [];
  const need=tests.filter(R=>R.length>1&&R.every(([,n])=>H%n===0));
  const filters=[];
  for(const [q,k] of decompose(H)) {
    const [n,D]=ds.get(q),s=gcd(n,k);
    ds.projected??=new Map();const code=q*10000+s;let allow=ds.projected.get(code);if(!allow){allow=new Set();for(const w of D)allow.add(Math.floor(w/n)%s*s+(w%n)%s);ds.projected.set(code,allow);}
    filters.push([s,allow]);
  }
  const out=[];
  for(let u=0;u<H;u++)for(let v=0;v<H;v++) {
    if(!filters.every(([s,allow])=>allow.has(u%s*s+v%s)))continue;
    if(need.every(R=>R.some(([,n,a,b,c])=>(a*u+b*v-c)%n!==0)))out.push([u,v]);
  }
  return out;
}
function greedy(rows,T,seed,tries=3) {
 if(!T.length)return [];
 if(!rows.length)return null;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);};
 const values=[],base=[],reverse=[];let bound=0;
 for(const [p,n,A,B]of rows){
   const a=new Uint16Array(T.length),cnt=new Uint32Array(n),grp=Array.from({length:n},()=>[]);
   let max=0;
   for(let j=0;j<T.length;j++){const w=(A*T[j][0]+B*T[j][1])%n;a[j]=w;cnt[w]++;if(cnt[w]>max)max=cnt[w];grp[w].push(j);}
   values.push(a);base.push(cnt);reverse.push(grp);bound+=max;
 }
 if(bound<T.length)return null;
 let best=null;
 for(let iter=0;iter<tries;iter++){
   const live=Uint8Array.from({length:T.length},()=>1),counts=base.map(a=>a.slice()),taken=new Uint8Array(rows.length),ls=[];let rem=T.length;
   while(rem&&(!best||ls.length<best.length)){
     let i=-1,c=-1,max=0,nt=0;
     for(let j=0;j<rows.length;j++)if(!taken[j]){const cc=counts[j];for(let s=0;s<cc.length;s++){const v=cc[s];if(v>max){i=j;c=s;max=v;nt=1;}else if(v&&v===max&&rand(++nt)===0){i=j;c=s;}}}
     if(!max)break;taken[i]=1;ls.push([...rows[i],c]);
     for(const j of reverse[i][c])if(live[j]){live[j]=0;rem--;for(let k=0;k<rows.length;k++)if(!taken[k])counts[k][values[k][j]]--;}
   }
   if(!rem&&(!best||ls.length<best.length))best=ls;
 }
 return best;
}
function nestedCandidates(old,pool,state,i,qsub,anchor,order) {
  const [X,Y]=xyTargets(old)[i],taken=new Set(state.fixed.map(r=>r[0]));
  const oldAt=atPoint(old,state.fixed,X,Y),subTests=oldAt.filter(R=>!R.some(([q,n,A,B,c])=>q===qsub&&(A*anchor[0]+B*anchor[1]-c)%n!==0)).map(R=>R.filter(t=>t[0]!==qsub));
  const ds=domains(subTests),available=pool.filter(r=>!taken.has(r[0]));
  for(const H of order) {
    if(H%qsub===0)continue;
    const T=possible(subTests,ds,H);
    if(!T.length)return {H,phases:[]};
    const cand=[];
    for(const row of available) {
      const [p,h,A,B,d]=row,s=(h%qsub===0?h/qsub:h);
      if(H%s===0)cand.push([p,s,A%s,B%s,row]);
    }
    const ls=greedy(cand,T,H,5931+i+H+anchor[0]*37+anchor[1],3);
    if(!ls)continue;
    const phases=[];
    for(const [p,k,a,b,row,c]of ls){const [_,h,A,B,dir]=row;let phase=c;
      if(h%qsub===0){
        const primary=(A*anchor[0]+B*anchor[1])%qsub;
        for(let j=0;phase%qsub!==primary && j<qsub;j++)phase+=k;
        if(phase%qsub!==primary)throw Error("incompatible CRT moduli");
        if(phase>=h)throw Error("CRT");
      }
      phases.push([p,h,A,B,dir,qphase(dir,X,Y),phase]);
    }
    return {H,phases};
  }
  return null;
}

const [targetText, secondaryText, outputName] = process.argv.slice(2);
if (!targetText || !secondaryText || !outputName) {
  throw Error("usage: node stripe_720_deep19_search.mjs PRIMARY_INDEX SECONDARY_PRIME OUTPUT.json");
}
const folder = dirname(fileURLToPath(import.meta.url));
const read = name => JSON.parse(readFileSync(join(folder, name), "utf8"));
const data = baseline(read), target = Number(targetText), secondary = Number(secondaryText);
if (!Number.isInteger(target) || target < 0 || target >= 43 || ![17,23,29,31,37,59].includes(secondary)) {
  throw Error("invalid primary index or secondary prime");
}
function recover(p) {
  const limit = p-1, e = Number(PERIOD%BigInt(limit));
  const [, ,B,C,D] = SOURCE;
  const a=power(2,B%limit,p), b=power(2,C%limit,p)*power(3,D%limit,p)%p;
  let d=gcd(e,limit);
  for(const r of PRIMARY)while(d%r===0&&power(a,d/r,p)===1&&power(b,d/r,p)===1)d/=r;
  const mixed=d%Q===0,h=mixed?d/Q:d;
  const [A,E]=coefficients(p,h,power(a,mixed?Q:1,p),power(b,mixed?Q:1,p));
  let dir=null;
  if(mixed) {
    const x=power(a,h,p),y=power(b,h,p);
    dir=-1;
    if(x!==1){let w=1;for(dir=0;dir<Q&&w!==y;dir++)w=w*x%p;if(dir===Q)throw Error("invalid 19-direction");}
  }
  return [p,h,A,E,dir];
}
function inputPhases(name) {
  const buf=Buffer.from(readFileSync(join(folder,name),"ascii").trim(),"base64");let i=0;
  function nat(){let n=0,w=1;while(i<buf.length){const v=buf[i++];n+=(v%128)*w;if(v<128)return n;w*=128;}throw Error("truncated packet");}
  const phases=[];let p=0;
  for(let n=nat();n>0;n--){p+=nat();const s=nat()-1,c=nat();phases.push([...recover(p),s<0?null:s,c]);}
  const count=nat();for(let j=0;j<count;j++){nat();nat();}
  if(i!==buf.length)throw Error("trailing bytes");
  return phases;
}
const filenames = readdirSync(folder).filter(n=>/^deep-19-(?:v[0-9]+|[0-9]+-case-[0-9]+)\.b64$/.test(n)).sort();
const fixed = filenames.flatMap(inputPhases), used = new Set(fixed.map(r=>r[0]));
if(used.size!==fixed.length)throw Error("repeated committed phase");
const S={fixed,closed:[]}, pool=enumerateSecondary(data.rows,secondary), point=xyTargets(data.old)[target];
const initial=domains(atPoint(data.old,fixed,...point)).get(secondary);
if(initial[0]!==secondary)throw Error("unrepresented secondary period");
const targets=[...initial[1]].map(q=>[Math.floor(q/secondary),q%secondary]);
const levels=[1,2,3,4,5,7,8,9,11,13,16,17,23,25,27,29,31,32,37,49,59,64,81,121,6,10,12,14,15,18,20,21,22,24,26,28,30,33,34,35,36,39,42,44,45,46,48,51,52,54,55,56,60,63,65,66,68,70,72,75,77,80,84,85,88,90,91,92,96,98,99,100,102,104,105,108,110,112,115,116,117,119,120];
const started=fixed.length,packet={target,secondary,input_packets:filenames,complete:false,cases:[],uncovered:[],new_phases:[]};
for(const cell of targets) {
  const hit=nestedCandidates(data.old,pool,S,target,secondary,cell,levels);
  if(hit){S.fixed.push(...hit.phases);packet.cases.push([...cell,hit.H]);}
  else packet.uncovered.push(cell);
  packet.new_phases=S.fixed.slice(started).map(([p,h,A,B,d,s,c])=>[p,s??-1,c]);
  writeFileSync(outputName+".tmp",JSON.stringify(packet)+"\n");renameSync(outputName+".tmp",outputName);
}
packet.complete=packet.uncovered.length===0;
writeFileSync(outputName+".tmp",JSON.stringify(packet)+"\n");renameSync(outputName+".tmp",outputName);
console.log(packet.cases.length,"secondary cases closed;",packet.uncovered.length,"uncovered;",packet.new_phases.length,"fresh primes");
