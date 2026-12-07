function vega(i,c,p){const n=3*i-1,a=3*i-2,b=a-1,N=n+8,sites=Array.from({length:N},(_,i)=>i);const weights=sites.map(j=>j<n?
  3-(j===0||j===2*i-1?2:0)+c*((j===0?1:0)-(j===i-1?1:0)-(j===2*i-1?1:0)):j<n+6?
  ((j-n)%3===2?b:a)-c*+((j-n)%3===1)-p*((j-n)%2):j===n+6?1+p:1-p);
 const edges=[];for(let j=0;j<N;j++)for(let k=0;k<j;k++){let e=j<n?(j-k>=i&&j-k<=2*i-1):k<n?(j<n+6&&(j-n)%3===Math.floor(k/i)):j<n+6?j-k===1||j-k===5:k<n+6?(k-n)%2===j-(n+6):true;if(e)edges.push([k,j]);}
 const positive=sites.filter(j=>weights[j]>0),edgepos=edges.filter(([a,b])=>weights[a]&&weights[b]).map(([a,b])=>[positive.indexOf(a),positive.indexOf(b)]);
 const degree=sites.map(j=>edges.reduce((s,[x,y])=>s+(x===j?weights[y]:y===j?weights[x]:0),0)),A=3*i-2,total=weights.reduce((s,z)=>s+z,0),r=(A+1-p+c)/2;
 const raw=weights.map((w,j)=>j<i||[1,2,4].includes(j-n)?w:j===n+5?r:0),cost=edges.reduce((s,[x,y])=>s+raw[x]*raw[y],0);
 return {i,c,p,sites,weights,degree,edges,positive,edgepos,total,r,raw,cost};
}
function audit(h){
 const {i,c,p,total:K,weights:w}=h,n=3*i-1,B=[0,1,2].map(k=>Array.from({length:k===2?i-1:i},(_,s)=>k*i+s)),Q=B.map(g=>g.reduce((a,j)=>a+2*w[j],0)),oute=w.slice(n),E=h.edges.filter(([j,k])=>j>=n&&k>=n).map(([j,k])=>[j-n,k-n]),deg=h.degree[h.positive[0]],cd=Q.map((_,g)=>deg-oute[g]-oute[g+3]),sum=z=>z.reduce((a,b)=>a+b,0);
 const table=B.map((group,g)=>{const next=B[(g+1)%3],U=Q[g],V=Q[(g+1)%3],tb=Array.from({length:U+1},()=>new Uint32Array(V+1));let row=0,ix=group.length-1;
 for(let x=1;x<=U;x++){while(ix>=0&&row>=2*w[group[ix]]){row=0;ix--;}if(ix<0)throw Error('fill');row++;let bq=0;for(let j=0;j<next.length;j++){let nb=2*w[next[j]],valid=g===2?j>ix:j>=ix;for(let k=1;k<=nb;k++)tb[x][bq+k]=tb[x-1][bq+k]+(valid?Math.max(0,bq+k-next.slice(0,g===2?ix+1:ix).reduce((s,z)=>s+2*w[z],0)):0);bq+=nb;}}
 return tb;});
 const Eopt=Array.from({length:K+1},()=>new Map());
 for(let m=0;m<256;m++){if(oute.some((w,j)=>!w&&(m>>j&1)))continue;const y=oute.map((a,j)=>m>>j&1?2*a:0),u=sum(y),outside=sum(E.map(([a,b])=>y[a]*y[b])),s0=[0,1,2].map(j=>y[j]+y[j+3]);for(let pivot=0;pivot<8;pivot++){if((m>>pivot&1)||!oute[pivot])continue;const z=sum(E.map(([a,b])=>a===pivot?y[b]:b===pivot?y[a]:0));for(let r=0;r<=2*oute[pivot];r++){let mass=K-u-r;if(mass<0||mass>sum(Q))continue;const v=s0.map((v,g)=>v+(pivot<6&&pivot%3===g?r:0)),b=outside+r*z+v[2]*mass,e=[v[0]-v[2],v[1]-v[2],b],s=e[0]+','+e[1],old=Eopt[mass].get(s);if(old===undefined||old[2]>b)Eopt[mass].set(s,e);}}}
 const options=Eopt.map((o,mass)=>{let vals=[...o.values()],out=[];for(let a=0;a<vals.length;a++){let z=vals[a],leave=false;for(let b=0;b<vals.length&&!leave;b++){if(a===b)continue;const y=vals[b],w=[z[0]-y[0],z[1]-y[1],0],ord=[0,1,2].sort((i,j)=>w[i]-w[j]);let d=z[2]-y[2],r=mass;for(let j of ord){let a=Math.min(r,Q[j]);d+=a*w[j];r-=a}if(d>0||(d===0&&b<a))leave=true;}if(!leave)out.push(z);}return out;});
 let min=Infinity,where,states=0;const C0=sum(Q.map((w,j)=>w*cd[j]));
 for(let x=0;x<=Q[0];x++)for(let y=0;y<=Q[1];y++)for(let z=0;z<=Q[2];z++){const s=x+y+z;if(s>K||!options[s].length)continue;states++;const X=Q[0]-x,Y=Q[1]-y,Z=Q[2]-z,off=2*(cd[0]*x+cd[1]*y+cd[2]*z)-C0;
 const lower=Math.max(x*y<y*z?Math.min(x*y,x*z):Math.min(y*z,x*z),table[0][x][y]+table[1][y][z]+table[2][z][x],off+Math.min(X*Y,Y*Z,Z*X),off+table[0][X][Y]+table[1][Y][Z]+table[2][Z][X]);
 let e=Infinity;for(const u of options[s])e=Math.min(e,u[2]+u[0]*x+u[1]*y);if(e+lower<min){min=e+lower;where=[x,y,z]}}
 return {lower_fourfold:min,where,states,exterior_options:sum(options.map(z=>z.length))};
}
const result=[];
for(let i=2;i<=25;i++) for(const c of [0,1]) for(const p of [0,1]) {
  const h=vega(i,c,p), r=audit(h), expected=i===2&&c===1?(p?60:68):4*h.cost;
  if(r.lower_fourfold!==expected)throw Error('unmatched lower bound at '+[i,c,p]);
  result.push({i,c,p,total:h.total,degree:9*i-6-c-p,...r});
}
console.log(JSON.stringify(result,null,2));
