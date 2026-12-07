const mixedWidths = function mixedWidths(K, qs, tail) {
 const size=2**K, mask=size-1, bits=Array.from({length:size},(_,i)=>1n<<BigInt(i));
 const full=(1n<<BigInt(size))-1n;
 const transitions=[0,1].map(a=>Array.from({length:size},(_,s)=>bits[(((s<<1)|a)^(s|(s>>1)))&mask]|bits[(((s<<1)|a)^(s|((s>>1)|(1<<(K-1)))))&mask]));
 function step(S,a){let out=0n; for(let s=0;s<size;s++) if(S&bits[s])out|=transitions[a][s];return out;}
 function apply(S,a,n){for(let t=0;t<n;t++)S=step(S,a);return S;}
 function close(S,a){for(let t=0;t<2*size;t++){const V=S|step(S,a);if(V===S)return S;S=V;}throw Error("no monotone closure");}
 function macro(S){const dark=step(S,0),light=apply(S,1,4);let out=0n;for(const q of qs){out|=apply(dark,1,q)|step(step(apply(light,0,q),1),0);}const dclose=close(apply(dark,1,tail),1),lclose=close(apply(light,0,tail),0);return {out:out|dclose|step(step(lclose,1),0),dark,light,dclose,lclose};}
 let S=full,stages=[];for(let t=0;t<=size;t++){const m=macro(S);stages.push(count(S));if(m.out===S)break;if((m.out&~S)!==0n)throw Error("nonnested");S=m.out;}
 function count(x){let n=0;while(x){x&=x-1n;n++;}return n;}
 function observed(S){let v=new Set;for(let s=0;s<size;s++)if(S&bits[s])v.add(s&1);return v.size===1?[...v][0].toString():"?";}
 function white(S,n){let p="";for(let t=0;t<n;t++){p+=observed(S);S=step(S,0);}return {p,end:S};}
 const m=macro(S), profiles=qs.map(q=>{const w=white(m.light,q);return {q,dark:observed(S),light:w.p,light_suffix:observed(step(w.end,1))};});
 const big=white(m.light,tail);
 return {K,qs,tail,stages,basin:"0x"+S.toString(16),profiles,big:{dark:observed(S),light:big.p,extension:observed(m.lclose),suffix:observed(step(m.lclose,1))}};
};
const result = [6,7,8,9,10].map(k => mixedWidths(k,[7,8],9));
console.log(JSON.stringify(result,null,2));
