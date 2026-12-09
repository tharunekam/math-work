"use strict";
const radial=({m,w,seed},degree=true)=>{const pairs=[],id=Array.from({length:m},()=>Array(m).fill(-1));for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j])}const dom=new Uint8Array(pairs.length).fill(127);for(const e of w)dom[e]=128;if(seed)dom.set(seed);const arcs=[];for(const [a,b] of pairs)for(const step of [1,-1]){const arc=[];for(let x=(a+step+m)%m;x!==b;x=(x+step+m)%m)arc.push([id[x][a],id[x][b]]);if(arc.length)arcs.push(arc)}const max=x=>32-Math.clz32(x),min=x=>max(x&-x);let pass=0;for(;;){pass++;let changed=false;for(const arc of arcs){let n=arc.length,S=[],can=[],pre=[true],suf=Array(n+1);suf[n]=true;for(let k=0;k<n;k++){const [a,b]=arc[k];const A=dom[a],B=dom[b];S.push((min(A)<max(B)?1:0)|(A&B?2:0)|(max(A)>min(B)?4:0));pre.push(pre[k]&&!!(S[k]&1));can.push(0)}for(let k=n-1;k>=0;k--)suf[k]=suf[k+1]&&!!(S[k]&4);let valid=false;for(let k=0;k<=n;k++){if(!pre[k])continue;for(const z of [0,1]){if(z&&(k===n||!(S[k]&2)))continue;if(!suf[k+z])continue;valid=true;for(let t=0;t<n;t++)can[t]|=t<k?1:t>=k+z?4:2}}if(!valid)return {ok:false,rule:'bisector',pass};for(let k=0;k<n;k++){const [a,b]=arc[k],A=dom[a],B=dom[b];let na=0,nb=0;for(let av=A;av;av&=av-1){const t=av&-av;let okB=0;if(can[k]&1)okB|=B&~(2*t-1);if(can[k]&2)okB|=B&t;if(can[k]&4)okB|=B&(t-1);if(okB){na|=t;nb|=okB}}if(!na||!nb)return {ok:false,rule:'sign',pass};if(na!==A||nb!==B)changed=true;dom[a]=na;dom[b]=nb}}if(degree){for(let x=0;x<m;x++)for(let t=1;t<128;t*=2){let count=0;const inc=id[x];for(let y=0;y<m;y++)if(y!==x&&dom[inc[y]]===t)count++;if(count>2)return {ok:false,rule:'pin',pass};if(count===2){for(let y=0;y<m;y++)if(y!==x&&dom[inc[y]]!==t&&(dom[inc[y]]&t)){dom[inc[y]]^=t;changed=true}}}}if(degree){for(let x=0;x<m;x++){const ids=id[x].filter(k=>k>=0&&dom[k]!==128);for(let S=1;S<127;S++){let pop=0;for(let z=S;z;z&=z-1)pop++;let k=0;for(const i of ids)if(!(dom[i]&~S))k++;if(k>2*pop)return {ok:false,rule:'hall',pass};if(k===2*pop)for(const i of ids)if((dom[i]&~S)&&(dom[i]&S)){dom[i]&=~S;changed=true}}}}if(degree){for(let x=0;x<m;x++){let seenD=false,previous=-1;for(let k=1;k<m;k++){const y=(x+k)%m,i=id[x][y];if(dom[i]===128){if(seenD&&previous>=0)return {ok:false,rule:'diameter-block',pass};seenD=true;previous=-1;continue}if(previous>=0){const a=seenD?i:previous,b=seenD?previous:i;const A=dom[a],B=dom[b];const lowbit=A&-A,highbit=1<<(31-Math.clz32(B));const lower=A&(highbit-1),upper=B&~(2*lowbit-1);if(!lower||!upper)return {ok:false,rule:'radial-order',pass};if(lower!==A||upper!==B)changed=true;dom[a]=lower;dom[b]=upper}previous=i}}}if(!changed)break}const cc=[];for(const [j,k] of pairs){for(let c=0;c<m;c++)for(let d=c+1;d<m;d++){if(c===j||c===k||d===j||d===k)continue;if((j<c&&c<k)!==(j<d&&d<k))continue;const a=dom[id[j][c]],b=dom[id[k][c]],u=dom[id[j][d]],v=dom[id[k][d]];if(![a,b,u,v].every(x=>(x&(x-1))===0))continue;if(a===u&&b===v)return {ok:false,rule:'same',pass};if(a===v&&b===u){let set=(1<<j)|(1<<k)|(1<<c)|(1<<d);for(let ix=cc.length-1;ix>=0;){let q=cc[ix]&set;if(q&&((q&=q-1))&&(q&(q-1))){set|=cc.splice(ix,1)[0];ix=cc.length-1}else ix--}cc.push(set)}}}const size=t=>{let n=0;for(;t;t&=t-1)n++;return n};if(cc.some(t=>size(t)>=8))return {ok:false,rule:'circle8',pass};return {ok:true,pass,fixed:[...dom].filter(x=>(x&(x-1))===0).length,circles:cc,circle:Math.max(0,...cc.map(size)),domains:Array.from(dom)}};

const ordinal=(bits,cap,base)=>{const table=new Uint8Array(262144);for(let i=0;i<bits.length;i++){const nib=parseInt(bits[i],16);for(let k=0;k<4;k++)table[4*i+k]=(nib>>k)&1}const counts=Array.from({length:256},(_,j)=>{let n=0;for(;j;j&=j-1)n++;return n});const memo=new Map(),quads={};return function grade(arg){const m=arg.m;if(!quads[m]){let id=Array.from({length:m},()=>Array(m)),off=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)id[i][j]=off++;quads[m]=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++)quads[m].push([id[a][b],id[a][c],id[a][d],id[b][c],id[b][d],id[c][d]])}let seed=arg.seed;for(;;){const src=base({...arg,seed});if(!src.ok)return src;const dom=src.domains;let changed=false;for(const q of quads[m]){const masks=q.map(i=>dom[i]);let size=1,key=0;for(const v of masks){size*=counts[v];key=256*key+v}if(size>cap)continue;let supp=memo.get(key);if(supp===undefined){supp=[0,0,0,0,0,0];const pick=[0,0,0,0,0,0];const rec=(k,pattern)=>{if(k===6){if(table[pattern])for(let i=0;i<6;i++)supp[i]|=pick[i];return}for(let v=masks[k];v;v&=v-1){const t=v&-v;pick[k]=t;rec(k+1,pattern|((31-Math.clz32(t))<<(3*k)))}};rec(0,0);if(memo.size<400000)memo.set(key,supp)}if(!supp[0])return {ok:false,rule:'ordinal-quad'};for(let j=0;j<6;j++)if(supp[j]!==masks[j]){changed=true;dom[q[j]]=supp[j]}}if(!changed)return src;seed=dom}}};

const perimeter=(C,D=1)=>{const triples=[],small=new Map();for(let a=0;a<8;a++)for(let b=a;b<8;b++)for(let c=b;c<8;c++){triples.push([a,b,c]);if(c<6)small.set(a*64+b*8+c,small.size)}
 const source=Array.from({length:8},(_,i)=>{const v=[];
 if(i===0){for(let j=0;j<6;j++){v.push([j,1,1,D+1],[j,1,0,D])}}
 else if(i===7){for(let j=0;j<6;j++){v.push([j,1,1,C+1],[j,0,1,C])}}
 else v.push([i-1,1,1,C*D-1],[i-1,1,0,C*D],[i-1,0,1,C*D],[i-1,0,0,C*D]);return v});
 const basis=triples.map(([a,b,c])=>{const M=new Map();for(const x of source[a])for(const y of source[b])for(const z of source[c]){const h=[x[0],y[0],z[0]].sort((j,k)=>j-k),idx=16*small.get(64*h[0]+8*h[1]+h[2])+4*(x[1]+y[1]+z[1])+x[2]+y[2]+z[2];M.set(idx,(M.get(idx)||0)+x[3]*y[3]*z[3])}return [...M]});
 return row=>{const v=new Float64Array(896);for(let i=0;i<120;i++)if(row[i])for(const [j,c] of basis[i])v[j]+=row[i]*c;let hi=false,lo=false;for(const a of v){if(a>0)hi=true;if(a<0)lo=true;if(hi&&lo)return false}return hi!==lo};
};

const testPrincipal=(strength)=>(m,domains,cache,gram)=>{const id=Array.from({length:m},()=>Array(m).fill(-1));let k=0;for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)id[a][b]=id[b][a]=k++;const ranks=domains.map(d=>(d&(d-1))===0?32-Math.clz32(d):0);let seen=new Set(),matrix=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++){const s=[ranks[id[a][b]],ranks[id[a][c]],ranks[id[a][d]],ranks[id[b][c]],ranks[id[b][d]],ranks[id[c][d]]];if(s.includes(0))continue;const key=s.join('');if(seen.has(key))continue;seen.add(key);let row=cache.get(key);if(row===undefined){row=gram(s);const lo=Math.min(...row),hi=Math.max(...row);if(!lo&&!hi)row=0;else if(lo>=0||hi<=0||strength(row))row=1;cache.set(key,row)}if(row===1)return 'gram';if(row!==0)matrix.push(row)}if(matrix.length<2)return null;const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t}return a};const rows=matrix.map(row=>row.map(BigInt));let n=0;for(let col=0;col<120&&n<rows.length;col++){let j=n;while(j<rows.length&&!rows[j][col])j++;if(j===rows.length)continue;[rows[n],rows[j]]=[rows[j],rows[n]];const pivot=rows[n],b=pivot[col];for(let i=0;i<rows.length;i++)if(i!==n&&rows[i][col]){const old=rows[i],a=old[col],g=gcd(a,b);const l=b/g,r=a/g;let den=0n,pos=false,neg=false;for(let k=0;k<old.length;k++){const x=old[k]*l-pivot[k]*r;old[k]=x;if(x>0n)pos=true;if(x<0n)neg=true;if(den!==1n)den=gcd(den,x)}if(pos!==neg)return 'gram-span';if(den>1n)for(let k=0;k<old.length;k++)old[k]/=den}n++}return null};

const mixed=(m,domains,cache,base,gram)=>{const why=base(m,domains,cache,gram);if(why)return why;
 const id=Array.from({length:m},()=>Array(m)),ranks=domains.map(x=>(x&(x-1))?0:32-Math.clz32(x));let q=0;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)id[i][j]=id[j][i]=q++;
 const rank=(u,v)=>u===v?0:ranks[id[u][v]];
 const mon=new Map(),key3=(a,b,c)=>{const x=Math.min(a,b,c),z=Math.max(a,b,c);return 64*x+8*(a+b+c-x-z)+z};
 let index=0;for(let a=0;a<8;a++)for(let b=a;b<8;b++)for(let c=b;c<8;c++)mon.set(key3(a,b,c),index++);
 const arr=[];let seen=new Set();
 function expand(code){const linear=code.map(k=>{const a=(k>>8)&15,b=(k>>4)&15,c=k&15;return Array.from({length:8},(_,i)=>(a>i?1:0)+(b>i?1:0)-(c>i?1:0))});const v=Array(120).fill(0);
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){const n=mon.get(key3(i,j,k));v[n]+=linear[0][i]*(linear[4][j]*linear[8][k]-linear[5][j]*linear[7][k])-linear[1][i]*(linear[3][j]*linear[8][k]-linear[5][j]*linear[6][k])+linear[2][i]*(linear[3][j]*linear[7][k]-linear[4][j]*linear[6][k])}return v}
 for(let o=0;o<m;o++){const pins=Array.from({length:m},(_,i)=>i).filter(i=>i!==o&&rank(i,o));if(pins.length<4)continue;
 const trip=[];for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++)for(let k=j+1;k<pins.length;k++)trip.push([pins[i],pins[j],pins[k]]);
 for(let i=0;i<trip.length;i++)for(let j=i+1;j<trip.length;j++){
   const u=trip[i],v=trip[j];let sig=[],ok=true;
   outer:for(const a of u)for(const b of v){let z=rank(a,b);if(a!==b&&!z){ok=false;break outer}let x=rank(a,o),y=rank(b,o);sig.push((Math.min(x,y)<<8)+(Math.max(x,y)<<4)+z)}
   if(!ok)continue;const key='m'+sig.join(',');if(seen.has(key))continue;seen.add(key);
   let row=cache.get(key);if(row===undefined){row=expand(sig);const low=Math.min(...row),high=Math.max(...row);if(!low&&!high)row=0;else if(low>=0||high<=0)row=1;cache.set(key,row)}
   if(row===1)return 'mixed-gram';if(row!==0)arr.push(row);
 }}
 if(arr.length<2)return null;
 for(let i=0;i<arr.length;i++)for(let j=0;j<i;j++){const a=arr[i],b=arr[j],seenDirs=new Set();
   for(let k=0;k<120;k++){const x=a[k],y=b[k];if(!x||!y)continue;const ratio=x/y;if(seenDirs.has(ratio))continue;seenDirs.add(ratio);
     let pos=false,neg=false;for(let t=0;t<120;t++){const v=x*b[t]-y*a[t];if(v>0)pos=true;if(v<0)neg=true;if(pos&&neg)break}
     if(pos!==neg)return 'mixed-span';
   }
   if(i>32)break;
 }
 return null;};

const gram=(r)=>{const linear=(a,b,c)=>Array.from({length:8},(_,i)=>(i<a?1:0)+(i<b?1:0)-(i<c?1:0));const A=linear(r[0],r[0],0),B=linear(r[1],r[1],0),C=linear(r[2],r[2],0),U=linear(r[0],r[1],r[3]),V=linear(r[0],r[2],r[4]),W=linear(r[1],r[2],r[5]);const out=Array(512).fill(0);for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){const a=Math.min(i,j,k),c=Math.max(i,j,k),b=i+j+k-a-c;out[a*64+b*8+c]+=A[i]*B[j]*C[k]+2*U[i]*V[j]*W[k]-A[i]*W[j]*W[k]-B[i]*V[j]*V[k]-C[i]*U[j]*U[k]}return out.filter((_,n)=>((n>>6)<=((n>>3)&7)&&((n>>3)&7)<=(n&7)))};

const branch=(m,root,limit,prop,check,poly,cache)=>{const pairs=[],id=Array.from({length:m},()=>Array(m)),sides=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j])}const D=new Set(root.g.w);for(let x=0;x<m;x++)for(let dir of [1,-1]){const s=[];for(let k=1;k<m;k++){const i=id[x][(x+dir*k+m)%m];if(D.has(i))break;s.push(i)}if(s.length)sides.push(s)}
let nodes=0,front=0,depth=0,terms={};const stop=k=>terms[k]=(terms[k]||0)+1;
const recur=(ds,h)=>{if(nodes>=limit){front++;return}nodes++;depth=Math.max(depth,h);let best=-1,choice=null;
for(const s of sides){const unf=s.filter(i=>(ds[i]&(ds[i]-1))!==0).length;if(!unf)continue;let options=[];const seq=[];const go=(j,last)=>{if(j===s.length){options.push(seq.slice());return}for(let z=last?ds[s[j]]&~((last<<1)-1):ds[s[j]];z;z&=z-1){const bit=z&-z;seq.push(bit);go(j+1,bit);seq.pop()}};go(0,0);if(!options.length){stop('side-order');return}let score=unf/(options.length-0.6);if(score>best){best=score;choice={s,options}}}
if(!choice){stop('unresolved_realization');return}
for(const seq of choice.options){if(nodes>=limit){front++;continue}const d=ds.slice();choice.s.forEach((i,j)=>d[i]=seq[j]);const a=prop({m,w:root.g.w,seed:d});if(!a.ok){stop(a.rule);continue}const why=check(m,a.domains,cache,poly);if(why)stop(why);else recur(a.domains,h+1)}};recur(root.domains,0);return{nodes,front,depth,terms,closed:!front&&!terms.unresolved_realization}};


function ptolemyRow(rank){
 const result=[];const diag=[rank[1],rank[4]],left=[rank[0],rank[5]],right=[rank[2],rank[3]];
 const coefficient=(pair,a,b)=>+(a<pair[0]&&b<pair[1])+(a!==b&&b<pair[0]&&a<pair[1]);
 for(let a=0;a<8;a++)for(let b=a;b<8;b++)result.push(coefficient(diag,a,b)-coefficient(left,a,b)-coefficient(right,a,b));
 return result;
}
function ptolemyTables(bits){
 let ordinary="",cyclic="",generalCount=0,circleCount=0;
 for(let i=0;i<bits.length;i++){let normal=0,rim=0;const init=parseInt(bits[i],16);
   for(let j=0;j<4;j++)if(init&(1<<j)){
     const n=4*i+j,rs=Array.from({length:6},(_,k)=>1+((n>>(3*k))&7)),row=ptolemyRow(rs);
     const low=Math.min(...row),high=Math.max(...row);if(low<0||high===0){normal|=1<<j;generalCount++;}
     if(low<0&&high>0||low===0&&high===0){rim|=1<<j;circleCount++;}
   }
   ordinary+=normal.toString(16);cyclic+=rim.toString(16);
 }
 return {ordinary,cyclic,generalCount,circleCount};
}
function circlePtolemyCheck(m,dom,cc,cache){
 if(!cc?.length)return null;
 const id=Array.from({length:m},()=>Array(m));let q=0;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)id[i][j]=id[j][i]=q++;
 const r=dom.map(v=>v&(v-1)?0:32-Math.clz32(v)),matrix=[],unique=new Set();
 for(const mask of cc){
   const V=Array.from({length:m},(_,i)=>i).filter(i=>mask&(1<<i));
   for(let a=0;a<V.length;a++)for(let b=a+1;b<V.length;b++)for(let c=b+1;c<V.length;c++)for(let d=c+1;d<V.length;d++){
     const [i,j,k,l]=[V[a],V[b],V[c],V[d]];
     const ranks=[r[id[i][j]],r[id[i][k]],r[id[i][l]],r[id[j][k]],r[id[j][l]],r[id[k][l]]];
     if(ranks.includes(0))continue;const key=ranks.join("");if(unique.has(key))continue;unique.add(key);
     let v=cache.get(key);if(!v){v=ptolemyRow(ranks);cache.set(key,v);}
     if(v.some(x=>x!==0))matrix.push(v.map(BigInt));
   }
 }
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r}return a;};
 let active=0;
 for(let c=0;c<36&&active<matrix.length;c++){
   let k=active;while(k<matrix.length&&!matrix[k][c])k++;if(k===matrix.length)continue;
   [matrix[active],matrix[k]]=[matrix[k],matrix[active]];
   const pivot=matrix[active],val=pivot[c];
   for(let i=0;i<matrix.length;i++)if(i!==active&&matrix[i][c]){
     const old=matrix[i][c],d=gcd(old,val),p=val/d,t=old/d;
     const v=matrix[i].map((x,j)=>p*x-t*pivot[j]);let pos=false,neg=false,g=0n;
     for(const x of v){if(x>0n)pos=true;if(x<0n)neg=true;if(g!==1n)g=gcd(g,x);}
     if(pos!==neg)return "cyclic-Ptolemy-span";matrix[i]=g>1n?v.map(x=>x/g):v;
   }
   active++;
 }
 return null;
}
function makeDistanceInequalityTest(ratio=[99,70]) {
  const palettes = new Map(), orbitEdges = new Map(), other = new Map();
  const gcd = (a,b) => b ? gcd(b,a%b) : Math.abs(a);
  const primitive = a => {const g=a.reduce(gcd,0);return g ? a.map(x=>x/g) : a;};
  function row(a,b,c,d) {
    const id=(a*9+b)*81+9*c+d;
    if(!palettes.has(id))palettes.set(id,Array.from({length:8},(_,i)=>(+(a>=i+1))+(b>=i+1)-(c>=i+1)-(d>=i+1)));
    return palettes.get(id);
  }
  function infeasible(facets) {
    const collected=new Map();
    for(const f of facets){
      if(f.every(x=>x<=0))return true;
      if(f.some(x=>x<0)){const g=primitive(f);collected.set(g.join(","),g);}
    }
    if(!collected.size)return false;
    let A=[...collected.values(),...Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j)))];
    while(A.length && A[0].length){
      const n=A[0].length;
      let k=0,best=Infinity;
      for(let j=0;j<n;j++){let p=0,q=0;for(const a of A){if(a[j]>0)p++;if(a[j]<0)q++;}
        if(p*q<best){best=p*q;k=j;}}
      const pos=[],neg=[],next=new Map();
      const save=a=>{if(a.every(x=>x<=0))return false;const v=primitive(a);next.set(v.join(","),v);return true;};
      for(const a of A){if(a[k]>0)pos.push(a);else if(a[k]<0)neg.push(a);else if(!save(a.filter((_,j)=>j!==k)))return true;}
      if(best>2000)return false;
      for(const a of pos)for(const b of neg){
        const den=gcd(a[k],-b[k]),x=-b[k]/den,y=a[k]/den,v=[];
        for(let j=0;j<n;j++)if(j!==k)v.push(x*a[j]+y*b[j]);
        if(v.some(t=>Math.abs(t)>1000000||!Number.isSafeInteger(t)))continue;
        if(!save(v))return true;
      }
      A=[...next.values()];
    }
    return false;
  }
  return function check(m,domains){
    let fours=orbitEdges.get(m);
    if(!fours){const id=Array.from({length:m},()=>Array(m));let e=0;
      for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)id[i][j]=e++;
      fours=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++)
        fours.push([id[a][c],id[b][d],id[a][b],id[c][d],id[a][d],id[b][c]]);orbitEdges.set(m,fours);}
    const lo=domains.map(v=>32-Math.clz32(v&-v)),hi=domains.map(v=>32-Math.clz32(v)),facets=new Set();
    for(const [a,b,c,d,e,f] of fours){facets.add(row(hi[a],hi[b],lo[c],lo[d]));facets.add(row(hi[a],hi[b],lo[e],lo[f]));}
    if(!other.has(m)){
      const id=Array.from({length:m},()=>Array(m));let k=0;
      for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)id[i][j]=id[j][i]=k++;
      const tris=[],cycles=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++)tris.push([id[i][j],id[i][k],id[j][k]]);
      for(let mask=1;mask<1<<m;mask++){const vertices=Array.from({length:m},(_,i)=>i).filter(i=>mask&(1<<i));
        if(vertices.length!==m && vertices.length!==m-1 && vertices.length!==m-2)continue;
        const sides=vertices.map((v,i)=>id[v][vertices[(i+1)%vertices.length]]),edges=[];
        for(const [i,v] of vertices.entries())for(const x of vertices.slice(i+1))edges.push(id[v][x]);cycles.push({sides,edges});}
      other.set(m,{tris,cycles});}
    const {tris,cycles}=other.get(m);
    for(const [x,y,z] of tris)for(const [a,b,c] of [[x,y,z],[x,z,y],[y,z,x]])facets.add(row(hi[a],hi[b],lo[c],0));
    facets.add(Array.from({length:8},(_,j)=>(j<7?ratio[0]:0)-ratio[1]));
    for(const {sides,edges} of cycles){
      let M=0;for(const e of edges)M=Math.max(M,hi[e]);
      facets.add(Array.from({length:8},(_,j)=>22*(M>j)-7*sides.reduce((a,e)=>a+(lo[e]>j),0)));
    }
    return infeasible(facets);
  };
}
function congruentFrames(base,cap,rankCount=8){
 const layouts=new Map();
 function layout(m){
   if(layouts.has(m))return layouts.get(m);
   const id=Array.from({length:m},()=>Array(m)),segments=[];let k=0;
   for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){id[a][b]=id[b][a]=k;segments.push([a,b,k++]);}
   const side=(a,b,x)=>((b-a+m)%m)<((x-a+m)%m)?0:1;
   const v={id,segments,side};layouts.set(m,v);return v;
 }
 const pop=v=>{let a=0;for(;v;v&=v-1)a++;return a;};
 return function grade(arg){
   let seed=arg.seed;const m=arg.m,{id,segments,side}=layout(m);
   for(;;){
     const result=base({...arg,seed});if(!result.ok)return result;
     const d=result.domains.slice(),rank=d.map(v=>v&(v-1)?0:32-Math.clz32(v));
     const groups=Array.from({length:rankCount+1},()=>[]);
     for(const [u,v,e] of segments)if(rank[e])for(const [a,b] of [[u,v],[v,u]]){
       const tab=new Map(),entries=[];
       for(let x=0;x<m;x++)if(x!==a&&x!==b){
         const l=rank[id[a][x]],r=rank[id[b][x]];if(!l||!r)continue;
         const key=2*((rankCount+1)*l+r)+side(a,b,x);
         if(tab.has(key))return {ok:false,rule:"frame-two-pins"};
         tab.set(key,x);entries.push([key,x]);
       }
       if(entries.length)groups[rank[e]].push({a,b,tab,entries});
     }
     let changed=false;const circles=[...(result.circles||[])];
     function merge(mask){
       if(pop(mask)<4)return;
       for(let i=circles.length-1;i>=0;){if(pop(circles[i]&mask)>=3){mask|=circles.splice(i,1)[0];i=circles.length-1;}else i--;}
       circles.push(mask);
     }
     for(const group of groups)for(const src of group)if(src.a<src.b)for(const dst of group)for(const parity of [0,1]){
       if(src===dst&&!parity)continue;
       const from=[src.a,src.b],to=[dst.a,dst.b];
       for(const [key,x] of src.entries){const y=dst.tab.get(key^parity);if(y!==undefined){from.push(x);to.push(y);}}
       if(from.length<3)continue;
       for(let i=0;i<from.length;i++)for(let j=0;j<i;j++){
         const e=id[from[i]][from[j]],f=id[to[i]][to[j]],common=d[e]&d[f];
         if(!common)return {ok:false,rule:"frame-distance"};
         if(common!==d[e]||common!==d[f]){d[e]=d[f]=common;changed=true;}
       }
       if(parity===0&&from.length>=3){
         const seen=new Set();
         for(const x of from){if(seen.has(x))continue;
           const component=new Set([x]),stack=[x];
           while(stack.length){const z=stack.pop();seen.add(z);
             for(let i=0;i<from.length;i++){
               let w;if(from[i]===z)w=to[i];else if(to[i]===z)w=from[i];else continue;
               if(!component.has(w)){component.add(w);stack.push(w);}
             }
           }
           if(component.size>=4)merge([...component].reduce((a,v)=>a|(1<<v),0));
         }
       }
     }
     if(circles.some(v=>pop(v)>=cap))return {ok:false,rule:"frame-circle"+cap};
     if(!changed)return {...result,circles,circle:Math.max(0,...circles.map(pop))};
     seed=d;
   }
 };
}
function strengthenedTwelve(roots,bits,limit,frameCap=0){
  const rank=ordinal(bits,96,radial),base=frameCap?congruentFrames(rank,frameCap):rank,geometry=makeDistanceInequalityTest(),ptolemy=new Map(),cache=new Map();
  const primary=testPrincipal(perimeter(13));
  function prop(arg){const v=base(arg);if(!v.ok)return v;const term=circlePtolemyCheck(12,v.domains,v.circles,ptolemy);return term?{ok:false,rule:term}:v;}
  function check(m,d,c,g){return mixed(m,d,c,primary,g)??(geometry(m,d)?"crossing-perimeter":null);}
  const records=[];
  for(const g of roots){
    const a=prop({m:12,w:g.w});
    if(!a.ok){records.push({edges:g.w,closed:true,root:a.rule});continue;}
    const root=check(12,a.domains,cache,gram);
    if(root){records.push({edges:g.w,closed:true,root});continue;}
    records.push({edges:g.w,...branch(12,{g,domains:a.domains},limit,prop,check,gram,cache)});
  }
  return records;
}
module.exports={makeDistanceInequalityTest,radial,ordinal,perimeter,testPrincipal,mixed,gram,branch,congruentFrames,circlePtolemyCheck};
if(require.main===module){
const fs=require("node:fs");
const [offset=0,shards=1,limit=3000]=process.argv.slice(2,5).map(Number);
const frameCap=process.argv[5]==="frames7"?7:process.argv[5]==="frames"?8:0;
if(!Number.isInteger(offset)||!Number.isInteger(shards)||offset<0||offset>=shards)throw Error("bad shard");
const graphs=JSON.parse(fs.readFileSync("twelve-orbits.json","utf8"));
const bits=fs.readFileSync("thirteen-absolute-quartets.hex","utf8").trim();
let seen=0,closed=0;
for(let i=offset;i<graphs.length;i+=shards){
  const row=strengthenedTwelve([graphs[i]],bits,limit,frameCap)[0];seen++;if(row.closed)closed++;
  console.log(JSON.stringify({i,...row}));
}
console.log(JSON.stringify({offset,shards,limit,seen,closed,remaining:seen-closed}));

}
