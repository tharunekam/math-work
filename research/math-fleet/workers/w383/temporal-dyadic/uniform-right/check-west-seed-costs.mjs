function eastAutomaton(width,limit=10000){
 const n=2**width,mask=n-1,all=(1n<<BigInt(n))-1n;
 const target=Array.from({length:3},()=>Array(n).fill(0n));
 for(let s=0;s<n;s++)for(let q=0;q<3;q++){
   const b=Number(q===2);
   if(q<2&&(s&1)!==q)continue;
   for(let r=0;r<2;r++){const next=(((s<<1)|b)^(s|((s>>>1)|(r<<(width-1)))))&mask;target[q][s]|=1n<<BigInt(next);}
 }
 const sets=[all],id=new Map([[all,0]]),edges=[];
 for(let i=0;i<sets.length;i++){
   const row=[];for(let q=0;q<3;q++){
     let t=0n;for(let s=0;s<n;s++)if((sets[i]>>BigInt(s))&1n)t|=target[q][s];
     if(t && !id.has(t)){if(sets.length>=limit)throw Error("subset limit "+limit);id.set(t,sets.length);sets.push(t);}
     row.push(t?id.get(t):-1);
   }edges.push(row);
 }
 return {width,states:sets.map(s=>s.toString(16)),edges};
}
function exploreWest(graph,H,maxFlips,measure,stateLimit=1000000){
 let states=[{row:1n, s:0, changes:0, trace:1n}], hist=[];
 for(let t=0;t<H;t++){
   const next=[],seen=new Map();
   for(const v of states){
    const b=Number(v.row&1n);
    for(const letter of b?[2]:[0,1]){
     const s=graph.edges[v.s][letter];if(s<0)continue;
     const east=BigInt(Number(letter===1));
     const row=(v.row>>1n)^(v.row|(v.row<<1n)|east);
     const nextBlack=Number(row&1n),changes=v.changes+(measure==="flips"?(nextBlack^b):measure==="black"?nextBlack:1-nextBlack);
     if(changes>maxFlips)continue;
     const key=row.toString(16)+'/'+s;
     const prior=seen.get(key);
     if(prior===undefined){seen.set(key,next.length);next.push({row,s,changes,trace:(v.trace<<1n)|BigInt(nextBlack)});}
     else if(next[prior].changes>changes)next[prior]={row,s,changes,trace:(v.trace<<1n)|BigInt(nextBlack)};
    }
   }
   states=next;
   if(states.length>stateLimit)return {cutoff:t+1,size:states.length,hist};
   let best=states.length?states.reduce((a,b)=>a.changes<b.changes?a:b):null;
   hist.push({t:t+1,states:states.length,min:best?.changes??null,trace:best?.trace.toString(16)||null});
   if(!states.length)break;
 }
 return {hist};
}

function physical(n,eastHex){let row=(BigInt('0x'+eastHex)<<1n)|1n,black=0,flips=0,prev=1;const trace=[1];
 for(let t=1;t<=n;t++){row=(row<<2n)^((row<<1n)|row);const b=Number(row>>BigInt(t)&1n);black+=b;flips+=prev^b;trace.push(b);prev=b;}
 return {black,white:n-black,flips,traceHex:BigInt('0b'+trace.join('')).toString(16)};
}

const graph=eastAutomaton(6),records=[];
for(const [N,metric,expected] of [[64,'black',20],[64,'white',21],[64,'flips',21],[128,'black',39],[128,'white',41],[128,'flips',42]]){
 const verified=exploreWest(graph,N,expected,metric), below=exploreWest(graph,N,expected-1,metric);
 const good=verified.hist.at(-1), bad=below.hist.at(-1);
 if(good.t!==N||good.min!==expected||bad.states!==0)throw Error('extremal cost');
 records.push({N,metric,expected,trace:good.trace,firstEmpty:bad.t});
}
const physicalWhite=physical(64,'4e7d9e29e1a072c4');
if(physicalWhite.white!==21)throw Error('invalid uncontrolled right witness');
console.log(JSON.stringify({records,physicalWhite},null,2));
