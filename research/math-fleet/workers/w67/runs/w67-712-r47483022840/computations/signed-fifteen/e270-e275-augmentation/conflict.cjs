// Enumerate orientations by branching on opposite arcs in an optimal independent choice of rows.
function decideConflict(D,budget,maxNodes=Infinity){
 const n=D.length,V=Array.from({length:n},(_,i)=>i),ban=new Uint16Array(n),cache=V.map(()=>new Map()),inf=budget+1;
 function minima(x,forbid){
   if(cache[x].has(forbid))return cache[x].get(forbid);
   const rs=D[x].map(by=>{for(let c=0;c<=budget;c++)for(const m of by[c])if(!(m&forbid))return [c,m];return [inf,0]});
   cache[x].set(forbid,rs);return rs;
 }
 let nodes=0,reject=0; const opt=new Uint8Array((n+1)*10),pick=new Int8Array((n+1)*10);
 function search(){
   if(++nodes>maxNodes)throw maxNodes;
   opt.fill(inf);pick.fill(-1);opt[0]=0;
   const all=V.map(x=>minima(x,ban[x]));
   for(let x=0;x<n;x++)for(let low=0;low<=1;low++)for(let hi=0;hi<=4;hi++){
     const cur=10*x+5*low+hi,v=opt[cur];if(v>budget)continue;
     for(let a=0;a<3;a++){
       let l=low+(a===0),h=hi+(a===2);if(l>1||h>4)continue;
       const j=10*(x+1)+5*l+h,t=v+all[x][a][0];if(t<opt[j]){opt[j]=t;pick[j]=a;}
     }
   }
   if(opt[10*n+9]>budget){reject++;return null;}
   const deg=Array(n),rows=Array(n);let j=10*n+9;
   for(let x=n-1;x>=0;x--){let a=pick[j];deg[x]=a;rows[x]=all[x][a][1];j-=10+5*(a===0)+(a===2);}
   let best=null,weight=-1;
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if((rows[a]>>b&1)&&(rows[b]>>a&1)){
     const q=minima(a,ban[a]|1<<b)[deg[a]][0]-all[a][deg[a]][0],r=minima(b,ban[b]|1<<a)[deg[b]][0]-all[b][deg[b]][0];
     const w=10*Math.min(q,r)+q+r;if(w>weight){weight=w;best=[a,b];}
   }
   if(!best)return {rows,degrees:deg.map(x=>x+4),lost:opt[10*n+9]};
   let [a,b]=best;ban[a]|=1<<b;const first=search();if(first)return first;ban[a]^=1<<b;
   ban[b]|=1<<a;const second=search();ban[b]^=1<<a;return second;
 }
 try{const witness=search();return {status:witness?'SAT':'UNSAT',nodes,rejected:reject,witness};}catch(e){if(e!==maxNodes)throw e;return {status:'UNKNOWN',nodes,rejected:reject};}
}
module.exports=decideConflict;
