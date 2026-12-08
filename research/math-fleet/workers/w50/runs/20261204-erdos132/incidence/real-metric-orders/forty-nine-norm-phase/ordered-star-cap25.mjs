function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function starSearch(e,sz,K,limit=100000,only=0,extra=true) {
 const F=field7(),V=Array.from({length:49},(_,i)=>i),cap=[0,5,5,4,5,4,4],bits=V.map(i=>1n<<BigInt(i)),ALL=(1n<<49n)-1n,idx=new Map(bits.map((v,i)=>[v,i])),center=Array.from({length:49},()=>new Uint8Array(7)),axes=V.map((v,i)=>V.filter(x=>x!==v));const norm=V.map(x=>V.map(y=>F.norm(F.sub(x,y)))),shell=V.map(x=>Array.from({length:7},(_,h)=>V.reduce((m,y)=>norm[x][y]===h?m|bits[y]:m,0n)));
 const lines=[],li=V.map(()=>[]);for(let a of [1,7,8,9,10,11,12,13]){const used=new Set;for(let x of V)if(!used.has(x)){const l=Array.from({length:7},(_,i)=>F.add(x,F.mul(i,a)));const k=lines.length;for(let v of l){used.add(v);li[v].push(k)}lines.push(l)}}
 const ld=new Int8Array(56),lm=lines.map(r=>r.reduce((m,x)=>m|bits[x],0n)), C=[],history=[];let remaining=ALL;
 const tab=Array.from({length:65536},(_,i)=>{let n=i,a=0;while(n){n&=n-1;a++}return a});
 function pc(m){return tab[Number(m&65535n)]+tab[Number((m>>16n)&65535n)]+tab[Number((m>>32n)&65535n)]+Number(m>>48n)}
 function take(x){for(const v of C)center[v][norm[v][x]]++;for(const v of C)center[x][norm[x][v]]++;for(const h of li[x])ld[h]++;C.push(x)}
 function drop(){const x=C.pop();for(const v of C){center[v][norm[v][x]]--;center[x][norm[x][v]]--}for(const h of li[x])ld[h]--}
 function rootKeys(){const seen=new Set(),keys=[];for(let s=0;s<128;s++)if(!seen.has(s)&&pc(BigInt(s))===sz){const A=V.slice(0,7).filter(v=>s>>v&1);keys.push(A);for(let u=1;u<7;u++)for(let a=0;a<7;a++)seen.add(A.reduce((m,x)=>m|1<<((a+u*x)%7),0))}return keys}
 function upper(P,need){let p=pc(P);if(p<need)return false;if(p===need)return true;
 for(let x of C){let loss=0;for(let h=1;h<7;h++){const avail=pc(P&shell[x][h]),a=cap[h]-center[x][h];if(avail>a)loss+=avail-a}if(p-loss<need)return false}
 return true}
 function allowed(x){for(let h=1;h<=6;h++){let q=0;for(let v of C)if(norm[v][x]===h)q++;if(q>cap[h])return false}return true}
 function pruned(P,x){P&=~bits[x];for(let j of li[x])if(ld[j]>=sz)P&=~lm[j];for(let v of C){if(v===x){for(let h=1;h<=6;h++)if(center[v][h]>=cap[h])P&=~shell[v][h]}else{let h=norm[v][x];if(center[v][h]>=cap[h])P&=~shell[v][h]}}
 for(let m=P;m;){const b=m&-m;m-=b;const j=idx.get(b);if(!allowed(j))P&=~b}return P}
 let nodes=0,capped=false,witness=null,counts={},lower=0;
 function rec(P){if(++nodes>limit){capped=true;return true}const n=C.length,need=K-n;counts[n]=(counts[n]||0)+1;lower=Math.max(n,lower);if(!need){witness=C.slice();return true}if(!upper(P,need))return false;
 let vs=[];for(let m=P;m;){let b=m&-m;m-=b;const x=idx.get(b);let w=0;for(let v of C){const h=norm[v][x],ts=cap[h]-center[v][h];w+=ts===1?pc(P&shell[v][h])*5:ts===2?pc(P&shell[v][h]):0}vs.push([x,w])}vs.sort((a,b)=>b[1]-a[1]||b[0]-a[0]);
 for(let [x]of vs){if(!upper(P,need))return false;P&=~bits[x];take(x);let Q=pruned(P,x);if(rec(Q))return true;drop()}return false}
 const keys=rootKeys(),root=keys[only];if(!root)return {noSuch:true};
 let line=V.slice(0,7).map(t=>F.mul(e,t)), P=ALL;for(const x of root.map(t=>F.mul(e,t))){take(x);P=pruned(P,x)}for(const x of line)P&=~bits[x];if(C.some(x=>[1,2,3,4,5,6].some(h=>center[x][h]>cap[h])))return {invalid:true,root};rec(P);
 return {e,sz,K,root,keys:keys.length,nodes,counts,capped,witness,lower}
}
const records=[];for(const s of [7,6,5])for(const e of [1,22]){const x=starSearch(e,s,25,4000000);if(x.capped||x.witness)throw Error('incomplete');records.push(x)}console.log(JSON.stringify(records,null,2));
