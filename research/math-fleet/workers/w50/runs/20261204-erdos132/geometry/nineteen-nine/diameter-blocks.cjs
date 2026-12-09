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
 const possible=(i,a,j,b)=>{
   if(Boolean(a&(1<<j))!==Boolean(b&(1<<i)))return false;
   for(let p=a;p;p&=p-1){const u=31-Math.clz32(p&-p);for(let q=b;q;q&=q-1){const v=31-Math.clz32(q&-q);if(!cross(Math.min(i,u),Math.max(i,u),j,v))return false;}}
   return true;
 };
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
   const r=remaining.map((list,j)=>j===at?[choice]:list.filter(v=>possible(at,choice,j,v)));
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
 const forced=rows.map(r=>r.reduce((a,b)=>a&b));
 const filtered=rows.map((rr,i)=>rr.filter(u=>forced.every((v,j)=>i===j||!v||[...Array(n).keys()].every(a=>!(u&(1<<a))||[...Array(n).keys()].every(b=>!(v&(1<<b))||cross(Math.min(i,a),Math.max(i,a),j,b))))));
 visit(filtered);return result;
}

function coverAtMost(edges,k){
 if(k<0)return false;
 if(!edges.length)return true;
 if(!k)return false;
 return edges[0].some(v=>coverAtMost(edges.filter(e=>!e.includes(v)),k-1));
}
module.exports={graphOrbits,coverAtMost};
