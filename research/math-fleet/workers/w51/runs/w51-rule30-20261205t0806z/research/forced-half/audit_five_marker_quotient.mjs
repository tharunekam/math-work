function quotient(k){const N=4**k,T=[[],[]];for(let s=0;s<N;s++)for(let b=0;b<2;b++){let u=0,v=b;for(let j=0;j<k;j++){let p=(s>>(2*j))&3;u|=((p&1)*2+(v^Number(!!p)))<<(2*j);v=p&1}T[b][s]=u}
let C=Array.from({length:N},(_,i)=>i),hist=[N],old=N,period;
for(let t=1;;t++){const dict=new Map;{const D=C.map((_,s)=>{const key=C[T[0][s]]+":"+C[T[1][s]];if(!dict.has(key))dict.set(key,dict.size);return dict.get(key)});C=D}hist.push(dict.size);if(dict.size===old){period=t-1;break}old=dict.size}
const K=Math.max(...C)+1,rep=[];for(let s=0;s<N;s++)rep[C[s]]??=s;
const F=[0,1].map(b=>rep.map(s=>C[T[b][s]]));
if(new Set(rep.map((_,i)=>F[0][i]+":"+F[1][i])).size!==K)throw Error("signature not injective");
for(let s=0;s<N;s++)for(let b=0;b<2;b++)if(F[b][C[s]]!==C[T[b][s]])throw Error("not a homomorphism");
const words=[];function visit(qs,w){if(w.length===15){if(qs.length===1)words.push(w);return}for(let b=0;b<2;b++)visit([...new Set(qs.map(i=>F[b][i]))],w+b)}
visit(rep.map((_,i)=>i),"");return {k,period,hist,physical_classes:C,representative:rep,quotient_transitions:F,markers_at_15:words}}

// Exact quotient extension counts for the length-fifteen marker language.
const result=quotient(5);
const F=result.quotient_transitions,physical=result.physical_classes;
const selected=[0,138,136,69,89,4,6,101,20,22,80,1];
let live=Array.from({length:32768},(_,i)=>i),counts=[];
const run=(w,c,n)=>{for(let j=0;j<n;j++)c=F[w>>j&1][c];return c};
for(const r of selected.slice(1)){live=live.filter(w=>run(w,physical[0],15)===run(w,physical[r],15));counts.push(live.length)}
if(live.join(",")!=="10922,22954")throw Error("incorrect 15-bit classification");
let fourteen=0;for(let w=0;w<16384;w++)if(selected.every(r=>run(w,physical[r],14)===run(w,physical[0],14)))fourteen++;
if(fourteen)throw Error("incomplete 14-bit witness set");
const physicalStep=(state,bit)=>{let out=0;for(let gate=0;gate<5;gate++){let x=state>>2*gate&3;out|=((x&1)*2+(bit^Number(!!x)))<<2*gate;bit=x&1}return out};
const trajectory=(state,code,n)=>{for(let j=0;j<n;j++)state=physicalStep(state,code>>j&1);return state};
const forms=live.map(code=>[...new Set(Array.from({length:1024},(_,s)=>trajectory(s,code,15)))].sort((a,b)=>a-b));
const continuations=live.map((code,i)=>{let delay=0;for(;;delay++){if(delay>5)throw Error("claimed marker has an unresolved continuation");let ok=true;for(let tail=0;tail<2**delay;tail++)if(new Set(forms[i].map(s=>trajectory(s,tail,delay))).size>1){ok=false;break}if(ok)return delay}});
if(forms[0].join()!=="85,341,725,853"||forms[1].join()!=="42,170,426,682"||continuations.join()!=="5,4")throw Error("physical witnesses disagree");
console.log(JSON.stringify({states:physical.length,quotient_size:F[0].length,selected,remaining_by_witness:counts,admitted_words_15:live,admitted_words_14:fourteen,physical_forms:forms,least_free_suffix_lengths:continuations,actual_binary_words:result.markers_at_15},null,2));
