function topConstraints(n,table){
 const m=n*(n-1)/2,bits=Array.from({length:m},(_,i)=>1n<<BigInt(i)),idx=(a,b)=>b*(b-1)/2+a,triples=Array.from({length:n},()=>Array.from({length:n},()=>Array(n)));
 let v=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const val=table[v++];if(val!=='0'&&val!=='1')throw Error('table sign');triples[a][b][c]=+val}
 if(v!==table.length)throw Error('table size');
 const chains=Array.from({length:n},()=>Array.from({length:6},()=>[0n,0n]));const starts=Array(n).fill(0n);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){starts[a]|=bits[idx(a,b)];
  for(let c=b+1;c<n;c++){const s=triples[a][b][c];chains[a][3][s]|=bits[idx(b,c)];
   for(let d=c+1;d<n;d++)if(triples[b][c][d]===s){chains[a][4][s]|=bits[idx(c,d)];
    for(let e=d+1;e<n;e++)if(triples[c][d][e]===s)chains[a][5][s]|=bits[idx(d,e)];
   }
  }
 }
 const R=bits.slice();let on=0n,off=0n;
 const add=(X,Y)=>{for(let i=0;i<m;i++)if(X&bits[i])R[i]|=Y};
 for(let a=0;a<n;a++){
  on|=chains[a][5][0];off|=chains[a][5][1];
  add(chains[a][3][1],chains[a][3][0]);add(starts[a],chains[a][4][0]);add(chains[a][4][1],starts[a]);
 }
 return {m,bits,R,on,off};
}
function countTop(n,table){
 const {m,bits,R,on,off}=topConstraints(n,table);
 for(let k=0;k<m;k++)for(let i=0;i<m;i++)if(R[i]&bits[k])R[i]|=R[k];
 const P=bits.map((_,i)=>{let x=0n;for(let j=0;j<m;j++)if(R[j]&bits[i])x|=bits[j];return x});
 let mustOn=0n,mustOff=0n;for(let i=0;i<m;i++){if(on&bits[i])mustOn|=R[i];if(off&bits[i])mustOff|=P[i]}
 if(mustOn&mustOff)return {total:'0',freeClasses:0,recursiveCalls:0};
 let free=((1n<<BigInt(m))-1n)&~(mustOff|mustOn),classMask=0n;
 for(let i=0;i<m;i++)if(free&bits[i]){classMask|=bits[i];free&=~(P[i]&R[i])}
 const selected=bits.map((b,i)=>classMask&b?i:-1).filter(i=>i>=0),memo=new Map;
 function size(mask){let k=0;while(mask){mask&=mask-1n;k++}return k}
 function count(mask){
  if(!mask)return 1n;if(memo.has(mask))return memo.get(mask);
  const head=mask&-mask;let component=head,previous=0n;
  while(previous!==component){previous=component;for(const i of selected)if(component&bits[i])component|=(R[i]|P[i])&mask}
  let value;if(component!==mask)value=count(component)*count(mask^component);
  else{let best=-1,merit=-1;for(const i of selected)if(mask&bits[i]){const score=size(R[i]&mask)*size(P[i]&mask);if(score>merit){merit=score;best=i}}
   value=count(mask&~R[best])+count(mask&~P[best]);
  }
  memo.set(mask,value);return value;
 }
 return {total:String(count(classMask)),freeClasses:selected.length,recursiveCalls:memo.size};
}
function extendAtTop(n,table,mask){
 let p=0,out='';for(let a=0;a<=n;a++)for(let b=a+1;b<=n;b++)for(let c=b+1;c<=n;c++)out+=c===n?String(Number(mask>>BigInt(b*(b-1)/2+a)&1n)):table[p++];
 return out;
}
function countByBranches(n,table){
 const {m,bits,R,on,off}=topConstraints(n,table);
 const reachable=bits.map((b,i)=>{let prev=0n,seen=b;while(prev!==seen){prev=seen;for(let j=0;j<m;j++)if(bits[j]&seen)seen|=R[j]}return seen});
 const into=bits.map((b,i)=>{let s=0n;for(let j=0;j<m;j++)if(reachable[j]&b)s|=bits[j];return s});
 let pos=0n,neg=0n;for(let i=0;i<m;i++){if(bits[i]&on)pos|=reachable[i];if(bits[i]&off)neg|=into[i]}
 if(pos&neg)return '0';const memo=new Map();
 function go(mask){if(!mask)return 1n;if(memo.has(mask))return memo.get(mask);let independent=0n,cnt=0,choice=-1;
  for(let i=m-1;i>=0;i--)if(mask&bits[i]){if(((reachable[i]|into[i])&mask)===bits[i]){independent|=bits[i];cnt++}else if(choice<0)choice=i}
  let ans;if(independent)ans=(1n<<BigInt(cnt))*go(mask&~independent);else ans=go(mask&~reachable[choice])+go(mask&~into[choice]);
  memo.set(mask,ans);return ans;
 }
 return String(go(((1n<<BigInt(m))-1n)&~(pos|neg)));
}
function anchoredCheck(cnf, n, table, seed, solveCNF, verifyRUP, cap=250000){
 const units=[];let k=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let d=b+1;d<n;d++){
  const sign=table[k++],id=cnf.ids.get('o'+[a,b,d].join(','));if(!id||(sign!=='1'&&sign!=='0'))throw Error('bad anchored triple');units.push(sign==='1'?id:-id);
 }
 if(k!==table.length)throw Error('bad anchored table length');
 const r=solveCNF(cnf.vars,cnf.clauses,units,cap,seed);
 if(r.unsat===true)return [true,r.conflicts,r.decisions,verifyRUP(cnf.vars,cnf.clauses,units,r.proof)];
 if(r.unsat===false){const t=r.assignment.slice(1,681).map(v=>v>0?'1':'0').join('');return [false,r.conflicts,r.decisions,t]}
 return [null,r.conflicts,r.decisions];
}
export {topConstraints,countTop,countByBranches,extendAtTop,anchoredCheck};
