function quotient(k){const N=4**k,T=[[],[]];for(let s=0;s<N;s++)for(let b=0;b<2;b++){let u=0,v=b;for(let j=0;j<k;j++){let p=(s>>(2*j))&3;u|=((p&1)*2+(v^Number(!!p)))<<(2*j);v=p&1}T[b][s]=u}
let C=Array.from({length:N},(_,i)=>i),hist=[N],old=N,period;
for(let t=1;;t++){const dict=new Map;{const D=C.map((_,s)=>{const key=C[T[0][s]]+":"+C[T[1][s]];if(!dict.has(key))dict.set(key,dict.size);return dict.get(key)});C=D}hist.push(dict.size);if(dict.size===old){period=t-1;break}old=dict.size}
const K=Math.max(...C)+1,rep=[];for(let s=0;s<N;s++)rep[C[s]]??=s;
const F=[0,1].map(b=>rep.map(s=>C[T[b][s]]));
if(new Set(rep.map((_,i)=>F[0][i]+":"+F[1][i])).size!==K)throw Error("signature not injective");
for(let s=0;s<N;s++)for(let b=0;b<2;b++)if(F[b][C[s]]!==C[T[b][s]])throw Error("not a homomorphism");
const words=[];function visit(qs,w){if(w.length===15){if(qs.length===1)words.push(w);return}for(let b=0;b<2;b++)visit([...new Set(qs.map(i=>F[b][i]))],w+b)}
visit(rep.map((_,i)=>i),"");return {k,period,hist,physical_classes:C,representative:rep,quotient_transitions:F,markers_at_15:words}}

const result=quotient(5);
if(JSON.stringify(result.markers_at_15)!=='["010101010101010","010101011001101"]')throw Error("language");
console.log(JSON.stringify(result,null,2));
