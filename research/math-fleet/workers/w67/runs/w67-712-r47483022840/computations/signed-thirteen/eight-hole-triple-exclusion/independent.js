function replayOne(){
 const pop=m=>{let r=0;for(;m;m&=m-1)r++;return r;},P=[];for(let o=0;o<5;o++)for(let u=0;u<o;u++)P.push([o,u]);
 const perm=[],canonical=new Set(),graphs=[];
 function genp(p,a){if(!a.length)perm.push(p);else for(const v of a)genp(p.concat(v),a.filter(t=>t!==v));}genp([],[0,1,2,3,4]);
 function rec(i,degree,edges){if(i===P.length){if(edges.length>10)return;let W=null;for(const p of perm){const w=edges.map(([a,b])=>(1<<p[a])|(1<<p[b])).sort((a,b)=>a-b).join(".");if(W===null||w<W)W=w;}if(!canonical.has(W)){canonical.add(W);graphs.push(edges.map(([a,b])=>(1<<a+3)|(1<<b+3)));}return;}
 const [a,b]=P[i],max=Math.min(3-degree[a],3-degree[b],10-edges.length);rec(i+1,degree,edges);for(let j=1;j<=max;j++){degree[a]++;degree[b]++;edges.push([a,b]);rec(i+1,degree,edges);}for(let j=0;j<max;j++){degree[a]--;degree[b]--;edges.pop();}}
 rec(0,[0,0,0,0,0],[]);
 const pool=Array.from({length:256},(_,m)=>m).filter(m=>pop(m&7)<=2&&pop(m&248)<=2),fc=[66,67,68,69,70,68,69,68,67],V=Array.from({length:13},(_,i)=>i);
 let trials=0,wellformed=0,tenRejected=0,graphRejected=0;const accepted=[];
 for(const graph of graphs){const base=Array.from({length:8},(_,v)=>3-(v<3?1:0)-graph.filter(m=>m>>v&1).length);for(let ai=0;ai<pool.length;ai++)for(let bi=ai;bi<pool.length;bi++){
 const A=pool[ai],B=pool[bi],cap=base.map((c,j)=>c-(A>>j&1)-(B>>j&1));if(cap.some(x=>x<0))continue;
 const empty=10-graph.length-cap.reduce((a,b)=>a+b,0);if(empty<0)continue;trials++;
 const word=[A,B,7,...graph,...cap.flatMap((c,i)=>Array(c).fill(1<<i)),...Array(empty).fill(0)],holes=Array.from({length:8},(_,j)=>word.reduce((m,r,i)=>m|((r>>j&1)<<i),0));
 if(new Set(holes).size!==8)continue;wellformed++;
 const signed=V.map(i=>i<2?38:37),d=V.filter(i=>i>=2&&pop(word[i])>=2),q=(a,b)=>d.includes(a)?6+(b<2?1:0):d.includes(b)?6+(a<2?1:0):null;
 const fixed=new Set();let viable=true;
 for(let i=0;i<13&&viable;i++)for(let j=0;j<i&&viable;j++)for(let k=0;k<j&&viable;k++){const vs=[i,j,k];if(vs.filter(v=>d.includes(v)).length<2)continue;
 const t=(1<<i)|(1<<j)|(1<<k),isHole=holes.includes(t),hc=holes.filter(x=>(x&t)===0).length,Q=[q(i,j),q(i,k),q(j,k)],cSum=Q.reduce((a,b)=>a+b,0)+pop(word[i]&word[j])+pop(word[i]&word[k])+pop(word[j]&word[k]);
 const possible=(isHole?[-1]:[0,1]).filter(w=>{if(w===1&&cSum>23)return false;
 const score=161-vs.reduce((a,v)=>a+signed[v],0)+Q.reduce((a,b)=>a+b,0)-w;if(score>fc[hc])return false;
 if(vs.includes(2)){const [x,y]=vs.filter(v=>v!==2),qq=q(x,y)-w;if(qq>6)return false;
 if((d.includes(x)&&pop(word[y]&~(word[2]|word[x]))===2||d.includes(y)&&pop(word[x]&~(word[2]|word[y]))===2)&&qq>5)return false;
 }return true;});if(!possible.length)viable=false;else if(possible.length===1&&possible[0]===1)fixed.add(t);
 }
 if(!viable){tenRejected++;continue;}for(let q=0;q<8192;q++)if(pop(q)===4&&V.filter(v=>q>>v&1).every(v=>fixed.has(q^(1<<v)))){viable=false;break;}
 if(!viable){graphRejected++;continue;}accepted.push({A,B,graph});
 }}return {canonicalGraphs:graphs.length,trials,wellformed,tenRejected,graphRejected,accepted};
}
console.log(JSON.stringify(replayOne()));
