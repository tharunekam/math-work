import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const read=name=>readFileSync(new URL(name,import.meta.url));
const sha=data=>createHash('sha256').update(data).digest('hex');
function auditPortfolios(rows, marked) {
  function adjacent(i,j) {
    if(i>j)return adjacent(j,i);
    if(i===j)return false;
    if(j<8)return 3<=j-i&&j-i<=5;
    if(i<8)return j<14&&Math.floor(i/3)===(j-8)%3;
    if(j<14)return j-i===1||j-i===5;
    if(i<14)return (i-8)%2===j-14;
    return i===14&&j===15;
  }
  const vs=Array.from({length:16},(_,i)=>i),I=vs.filter(i=>(marked>>i)&1),L=16-I.length,edges=[];
  for (const i of vs)for(let j=i+1;j<16;j++)if(adjacent(i,j))edges.push([i,j]);
  if(edges.length!==41||edges.some(([i,j])=> (marked>>i)&(marked>>j)&1))throw Error('Original independent domain mismatch');
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function select(n,den,word,i) {
    const kind=Math.floor(word/1114112),enc=word%1114112,mask=Math.floor(enc/17),p=enc%17-1;
    if(!Number.isInteger(word)||word<0||kind>5||mask>>16||marked&mask||
        (p>=0&&(((marked|mask)>>p)&1))) throw Error('Invalid original outside policy');
    const k=vs.filter(v=>(mask>>v)&1).length,D=4*den*L;
    const cap=vs.map(j=>(marked>>j)&1 ? (j===i?4*L*(den-n):0) : 4*n);
    const s=vs.map(j=>(mask>>j)&1 ?4*n:0);
    if(kind===0) {
      const g=2*k+Number(p>=0);
      if(p>=0)s[p]=2*n;
      s[i]=2*(den*L-g*n);
    }else {
      if(p<0)throw Error('Variable pivot absent');
      const a=kind-1;
      s[i]=a*L*(den-n);
      s[p]=(2-a)*den*L+(a*L-4*k)*n;
    }
    if(s.some((v,j)=>v<0||v>cap[j])||
       s.reduce((t,v)=>t+v,0)*2!==D||cap.reduce((t,v)=>t+v,0)!==D) throw Error('Physical selection violates capacity or half mass');
    return [s.map(BigInt),BigInt(D)];
  }
  function form(x,y){return edges.reduce((t,[i,j])=>t+x[i]*y[j]+x[j]*y[i],0n);}
  let last=[1,2],worst=[0n,1n],control=[0n,1n],at=null,count=0,terms=0;
  function update(pair,n,d){if(n*pair[1]>pair[0]*d){pair[0]=n;pair[1]=d;return true}return false;}
  for(const [l,h,d,pol]of rows){
    if(!(l< h&&l*last[1]===d*last[0]&&h<=d))throw Error('Gap or overlap in total mass');
    last=[h,d];terms+=pol.length;
    if(pol.some(([_,n])=>!Number.isSafeInteger(n)||n<=0)||pol.reduce((t,x)=>t+x[1],0)!==1000000)throw Error('Invalid probability portfolio');
    for(const i of I) {
      let a=0n,b=0n,c=0n,S=BigInt(4*d*L),den=2000000n*S*S;
      for(const [w,n]of pol) {
        const [x,dx]=select(l,d,w,i),[y,dy]=select(h,d,w,i);
        if(dx!==S||dy!==S)throw Error('Wrong scale');
        a+=BigInt(n)*form(x,x);b+=BigInt(n)*form(x,y);c+=BigInt(n)*form(y,y);
      }
      for(const v of [a,b,c])update(control,v,den);
      if(update(worst,a,den))at=[l,h,d,i,'left'];
      if(update(worst,c,den))at=[l,h,d,i,'right'];
      if(b>a&&b>c){
        const q=2n*b-a-c;
        if(update(worst,a*q+(b-a)**2n,den*q))at=[l,h,d,i,'stationary'];
      }
      count+=3;
    }
  }
  if(last[0]!==last[1]||50n*worst[0]>=worst[1])throw Error('Incomplete or non-strict portfolio');
  function reduced(pair){const g=gcd(...pair);return pair.map(x=>String(x/g));}
  return {mask:marked,marked_vertices:I.length,mass_intervals:rows.length,policies:terms,
          ordered_corner_controls:count,bernstein_upper:reduced(control),maximum:reduced(worst),maximizing:at};
}
function auditIndependentFour(marked, rows) {
  const edges = [];
  function adjacent(u, v) {
    if (u > v) return adjacent(v, u);
    if (u === v) return false;
    if (v < 8) return 3 <= v - u && v - u <= 5;
    if (u < 8) return v < 14 && Math.floor(u / 3) === (v - 8) % 3;
    if (v < 14) return v - u === 1 || v - u === 5;
    if (u < 14) return (u - 8) % 2 === v - 14;
    return u === 14 && v === 15;
  }
  for (let u = 0; u < 16; u++)
    for (let v = u+1; v < 16; v++)
      if (adjacent(u, v)) edges.push([u,v]);
  if (edges.length !== 41) throw Error('Original graph mismatch');

  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  const sum = xs => xs.reduce((x, y) => x + y, 0);
  const uniform = m => Array.from({length: 16}, (_, i) => (m >> i) & 1);
  const permutations = xs => xs.length === 0 ? [[]] : xs.flatMap(
    x => permutations(xs.filter(y => y !== x)).map(rest => [x, ...rest]));
  const orders = permutations([0,1,2,3,4]);

  function midpoint(a, b) {
    const da = sum(a), db = sum(b);
    const w = a.map((x, i) => x*db + b[i]*da);
    const g = w.reduce(gcd, 0);
    return w.map(x => x/g);
  }
  function half(w, code) {
    if (!Number.isSafeInteger(code) || code<0 || code>65535*17+16) throw Error('Invalid policy word');
    const mask = Math.floor(code/17), pivot = code%17-1;
    const x = w.map((a, i) => (mask>>i)&1 ? 2*a : 0);
    if (x.some((a, i) => (mask>>i)&1 && a === 0)) throw Error('Inactive full vertex');
    const residue = sum(w)-sum(x);
    if (pivot === -1) {
      if (residue !== 0) throw Error('Inexact half mass');
    } else {
      if ((mask>>pivot)&1 || residue<=0 || residue>=2*w[pivot]) throw Error('Infeasible pivot');
      x[pivot] = residue;
    }
    if (sum(x)!==sum(w) || x.some((a,i)=>a<0 || a>2*w[i])) throw Error('Invalid physical half');
    return [x, 2*sum(w)];
  }
  function det(a) {
    if (a.length===0) return 1n;
    if (a.length===1) return a[0][0];
    let total=0n;
    for (let j=0; j<a.length; j++) {
      const minor=a.slice(1).map(row=>row.filter((_,col)=>col!==j));
      total+=(j%2 ? -1n : 1n)*a[0][j]*det(minor);
    }
    return total;
  }

  let bound=[0n,1n], maximizing, leaves=0, splits=0, depth=0;
  const seen=new Set();
  function checkValue(n,q,row) {
    if (q<=0n || 50n*n>=q) throw Error('Non-strict upper bound on '+row);
    if (n*bound[1]>q*bound[0]) {
      bound=[n,q];
      maximizing=row;
    }
  }
  function checkLeaf(capacities, words, level, row) {
    if (words.length!==5) throw Error('Invalid corner count');
    const halfs=capacities.map((w,i)=>half(w,words[i]));
    const den=halfs.reduce((d,[,b])=>d/gcd(d,b)*b,1);
    if (!Number.isSafeInteger(den) || halfs.some(([,b])=>den%b!==0)) throw Error('Inexact common scale');
    const xs=halfs.map(([x,b])=>x.map(v=>BigInt(v)*BigInt(den/b)));
    const matrix=xs.map(x=>xs.map(y=>edges.reduce((s,[u,v])=>s+x[u]*y[v]+x[v]*y[u],0n)));
    const normal=2n*BigInt(den)**2n;
    leaves++;
    depth=Math.max(depth,level);
    for (let mask=1; mask<32; mask++) {
      const face=[0,1,2,3,4].filter(i=>(mask>>i)&1);
      const k=face.pop(), last=matrix[k][k];
      if (face.length===0) { checkValue(last,normal,row); continue; }
      const g=face.map(i=>matrix[i][k]-last);
      const h=face.map(i=>face.map(j=>matrix[i][j]-matrix[i][k]-matrix[j][k]+last));
      // A maximum on a flat direction also occurs on a proper face.
      let negative=true;
      for (let n=1; n<=face.length; n++) {
        const minor=h.slice(0,n).map(r=>r.slice(0,n));
        if ((n%2 ? -1n : 1n)*det(minor)<=0n) {negative=false;break;}
      }
      if (!negative) continue;
      const signed=det(h), sign=signed<0n ? -1n : 1n, base=sign*signed;
      const point=face.map((_,j)=>sign*det(h.map((r,i)=>r.map((a,col)=>col===j ? -g[i] : a))));
      if (point.some(x=>x<=0n) || point.reduce((s,x)=>s+x,0n)>=base) continue;
      const value=last*base+point.reduce((s,x,i)=>s+x*g[i],0n);
      checkValue(value,base*normal,row);
    }
  }
  const I=Array.from({length:16},(_,i)=>i).filter(i=>(marked>>i)&1);
  if(I.length!==4 || edges.some(([i,j])=>(marked>>i)&(marked>>j)&1))throw Error('Expected an independent four-set');
  const groups=[65535^marked,...I.map(i=>1<<i)];
  for(const row of rows){
    const h=row[0];if(!Number.isInteger(h)||!orders[h]||seen.has(h))throw Error('Invalid or repeated order');
    seen.add(h);let m=0;const corners=orders[h].map(i=>uniform(m|=groups[i]));
    checkLeaf(corners,row.slice(1),0,[marked,h]);
  }
  if(seen.size!==120)throw Error('Incomplete four-simplex coverage');
  const g=gcd(bound[0],bound[1]);
  return {orders:rows.length,physical_edges:edges.length,maximum:[String(bound[0]/g),String(bound[1]/g)],maximizing};
}

const raw=read('physical-policies.json');
if(sha(raw)!=='88b0ac4ad433742cd36862ac40a21b90147f19167965a0affa6aa10de6339cb2')throw Error('Physical certificate digest');
const data=JSON.parse(raw);
if(sha(read(data.source.file))!==data.source.lean_sha256)throw Error('Original Lean graph digest');
const adjacency=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
const original=[];
for(let m=1;m<65536;m++){
  let independent=true,maximal=true;
  for(let i=0;i<16;i++){
    if((m>>i)&1){if(m&adjacency[i]){independent=false;break;}}
    else if(!(m&adjacency[i]))maximal=false;
  }
  if(independent&&maximal)original.push(m);
}
const actual=new Set();
for(const perm of data.automorphisms){
  if(perm.length!==16||new Set(perm).size!==16||perm.some(v=>!Number.isInteger(v)||v<0||v>=16))throw Error('Invalid permutation');
  for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(((adjacency[i]>>j)&1)!==((adjacency[perm[i]]>>perm[j])&1))throw Error('Incorrect automorphism');
}
for(const [rep,orbit]of data.orbits){
  const images=new Set(data.automorphisms.map(perm=>perm.reduce((m,v,i)=>m|(((rep>>i)&1)<<v),0)));
  if(images.size!==orbit.length||orbit.some(m=>!images.has(m)||actual.has(m)))throw Error('Orbit mismatch');
  for(const mask of orbit)actual.add(mask);
}
if(actual.size!==original.length||original.length!==30||original.some(m=>!actual.has(m)))throw Error('Missing maximal independent set');
const names=Object.keys(data.portfolios).map(Number);
if(!data.orbits.every(([m])=>names.includes(m)||m===data.four_mark_orders.mask)||data.orbits.length!==11||names.length!==10)throw Error('Missing representative');
const scores=names.map(m=>auditPortfolios(data.portfolios[m],m));
const four=auditIndependentFour(data.four_mark_orders.mask,data.four_mark_orders.rows);
for(const s of [...scores,four]){
  if(256n*BigInt(s.maximum[0])>5n*BigInt(s.maximum[1]))throw Error('Incorrect claimed upper');
}
const result={portfolios:scores,four,upper:[5,256],gap:[3,6400],
              intervals:scores.reduce((t,s)=>t+s.mass_intervals,0),
              policy_entries:scores.reduce((t,s)=>t+s.policies,0),
              controls:scores.reduce((t,s)=>t+s.ordered_corner_controls,0)};
if(result.intervals!==96||result.policy_entries!==183||result.controls!==1470)throw Error('Wrong physical inventory');
console.log(JSON.stringify(result,null,2));
