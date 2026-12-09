'use strict';
function graphOrbits(n,K=9,E=11){
 const bits=x=>{let k=0;for(;x;x&=x-1)k++;return k};
 const rows=Array.from({length:n},(_,i)=>{let a=[];for(let l=1;l<=K;l++)for(let r=Math.max(l,n-K);r<n;r++){
  if(r-l+1>2*E-n+1)continue;
  let mask=0;for(let s=l;s<=r;s++)mask|=1<<((i+s)%n);
  a.push(mask);
 }return a});
 const canon=new Map(),result=[];
 const cross=(a,b,c,d)=>(a===c||a===d||b===c||b===d)||((a<c&&c<b)!==(a<d&&d<b));
 function visit(remaining) {
  let sum=0,at=-1,size=Infinity;
  for(let i=0;i<n;i++){if(!remaining[i].length)return;sum+=Math.min(...remaining[i].map(bits));if(remaining[i].length>1&&remaining[i].length<size){at=i;size=remaining[i].length}}
  if(sum>2*E)return;
  if(at===-1){
   const edge=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(remaining[i][0]&(1<<j))edge.push([i,j]);
   for(const [a,b] of edge)for(const [c,d] of edge)if(!cross(a,b,c,d))return;
   const raw=edge.map(([a,b])=>a*n+b).sort((a,b)=>a-b).join(',');
   if(canon.has(raw))return;
   for(let s=0;s<n;s++)for(const d of [1,-1]){
    const tag=edge.map(([a,b])=>{let x=(s+d*a+n)%n,y=(s+d*b+n)%n;return n*Math.min(x,y)+Math.max(x,y)}).sort((a,b)=>a-b).join(',');
    canon.set(tag,1);
   }
   result.push(edge);return;
  }
  for(const choice of remaining[at]){
   const r=remaining.map((list,j)=>j===at?[choice]:list.filter(v=>Boolean(v&(1<<at))===Boolean(choice&(1<<j))));
   let changed=true,valid=true;
   while(changed&&valid){
    changed=false;
    for(let i=0;i<n;i++){
     if(!r[i].length){valid=false;break;}const fixed=r[i].reduce((a,b)=>a&b),possible=r[i].reduce((a,b)=>a|b);
     for(let j=0;j<n;j++)if(j!==i&&(!(possible&(1<<j))||(fixed&(1<<j)))){
      const old=r[j].length;r[j]=r[j].filter(v=>Boolean(v&(1<<i))===Boolean(fixed&(1<<j)));if(r[j].length!==old)changed=true;
     }
    }
   }
   if(valid)visit(r);
  }
 }
 visit(rows);return result;
}

function forcedCircles(n,edges,K=9){
 const ids=Array.from({length:n},()=>Array(n).fill(-1)),pairs=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){ids[i][j]=ids[j][i]=pairs.length;pairs.push([i,j]);}
 const top=1<<(K-1),dom=Array(pairs.length).fill(top-1);
 for(const [a,b] of edges)dom[ids[a][b]]=top;
 const ord=[];
 for(let i=0;i<n;i++){let passed=false,prev=-1;for(let k=1;k<n;k++){
   const e=ids[i][(i+k)%n];
   if(dom[e]===top){passed=true;prev=-1;continue;}
   if(prev>=0)ord.push(passed?[e,prev]:[prev,e]);prev=e;
 }}
 for(;;){let changed=false;for(const [i,j] of ord){
   const a=dom[i],b=dom[j],u=a&((1<<(31-Math.clz32(b)))-1),v=b&~(2*(a&-a)-1);
   if(!u||!v)return {impossible:true};
   if(u!==a||v!==b)changed=true;
   dom[i]=u;dom[j]=v;
 }if(!changed)break;}
 const circ=[];
 function add(set){for(let i=0;i<circ.length;){let v=circ[i]&set;if(v&&(v&=v-1)&&(v&(v-1))){set|=circ.splice(i,1)[0];i=0;}else i++;}circ.push(set);}
 for(const [i,j] of pairs)for(let c=0;c<n;c++)for(let d=0;d<c;d++){
  if([i,j].includes(c)||[i,j].includes(d)||((i<c&&c<j)!==(i<d&&d<j)))continue;
  const a=dom[ids[i][c]],b=dom[ids[j][c]],u=dom[ids[i][d]],v=dom[ids[j][d]];
  if(a===v&&b===u&&!(a&(a-1))&&!(b&(b-1)))add((1<<i)|(1<<j)|(1<<c)|(1<<d));
 }
 const bits=x=>{let k=0;for(;x;x&=x-1)k++;return k};
 return {circle:Math.max(0,...circ.map(bits))};
}

module.exports={graphOrbits,forcedCircles};
if(require.main===module){
const n=17,rows=graphOrbits(n).map(edges=>({edges,forced:forcedCircles(n,edges).circle}));
const histogram={};for(const r of rows)histogram[r.forced]=(histogram[r.forced]||0)+1;
if(JSON.stringify(histogram)!==JSON.stringify({14:1,15:8,16:54,17:36}))throw Error('unexpected endpoint closure');
console.log(JSON.stringify({n,histogram,rows}));
}
