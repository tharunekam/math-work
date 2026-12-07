// Rank a permutation by its maximal consecutive signed intervals. Long
// permutations close to a natural or reversed path have short ranks.
const fact=[1n];
for(let i=1;i<=21;i++)fact.push(fact.at(-1)*BigInt(i));
function choose(n,k){return k<0 || k>n?0n:fact[n]/(fact[k]*fact[n-k]);}
function division(x,b){return [x/b,Number(x%b)];}
function permRank(p){
  const pool=Array.from({length:p.length},(_,i)=>i);let r=0n;
  for(const v of p) {const j=pool.indexOf(v);if(j<0)throw Error('permutation');r=r*BigInt(pool.length)+BigInt(j);pool.splice(j,1);}
  return r;
}
function permUnrank(n,r) {
  const d=Array(n),q=Array.from({length:n},(_,i)=>i);
  for(let i=n-1;i>=0;i--)[r,d[i]]=division(r,BigInt(n-i));
  if(r)throw Error('permutation rank outside range');
  return d.map(i=>q.splice(i,1)[0]);
}
function offset(n,k) {
  let start=0n;
  for(let h=1;h<k;h++)start+=choose(n-1,h-1)*fact[h]*(1n<<BigInt(h));
  return start;
}
function rankIntervals(p) {
  const n=p.length,inv=Array(n);p.forEach((v,i)=>{inv[v]=i;});
  const first=[0];
  for(let v=1;v<n;v++)if(Math.abs(inv[v-1]-inv[v])!==1)first.push(v);
  let cuts=0n;
  for(let i=1;i<first.length;i++)cuts+=choose(first[i]-1,i);
  const blocks=first.map((v,i)=>({i,left:Math.min(inv[v],inv[(first[i+1]??n)-1]),down:inv[v]>inv[(first[i+1]??n)-1]})).sort((a,b)=>a.left-b.left);
  let signs=0n;
  for(let j=0;j<blocks.length;j++)if(blocks[j].down)signs|=1n<<BigInt(j);
  const k=blocks.length;
  return offset(n,k)+(cuts*fact[k]+permRank(blocks.map(q=>q.i)))*(1n<<BigInt(k))+signs;
}
function unrankIntervals(n,r) {
  let k=1;
  while(k<n && offset(n,k+1)<=r)k++;
  r-=offset(n,k);
  const radix=1n<<BigInt(k), signs=r%radix,middle=r/radix;
  let cuts=middle/fact[k];
  const sequence=permUnrank(k,middle%fact[k]),first=Array(k);first[0]=0;
  for(let i=k-1;i>=1;i--){let v=n-2;while(v>=i && choose(v,i)>cuts)v--;first[i]=v+1;cuts-=choose(v,i);}
  if(cuts)throw Error('invalid cuts rank');
  const p=[];
  sequence.forEach((s,j)=>{const a=first[s], b=first[s+1]??n;
    if(signs&(1n<<BigInt(j))){for(let q=b-1;q>=a;q--)p.push(q);}
    else for(let q=a;q<b;q++)p.push(q);
  });
  return p;
}
export function compactBank(order,bank) {
  const out=[];let p=0;
  const emit=x=>{do{const b=Number(x%128n);x/=128n;out.push(b+(x?128:0));}while(x);};
  while(p<bank.length) {
    const s=bank[p++],row=[];let word=0,bits=0;
    while(row.length<s){if(bits<5){word|=bank[p++]<<bits;bits+=8;}row.push(word&31);word>>>=5;bits-=5;}
    const n=Math.max(s,Math.max(...row)+1);
    const vector=row.concat(Array.from({length:n},(_,i)=>i).filter(v=>!row.includes(v)));
    const interval=2n*rankIntervals(vector),direct=2n*permRank(vector)+1n,rank=interval<direct?interval:direct;
    emit(2n*rank+BigInt(n!==order||s!==order));
    if(n!==order||s!==order){out.push(n,s);}
  }
  return Uint8Array.from(out);
}
export function expandBank(order,input) {
  let p=0;const out=[];
  function read(){if(p>=input.length)throw Error('truncated bank');return input[p++];}
  function nat(){let q=0n;for(let i=0;i<14;i++){const b=read();q+=BigInt(b&127)<<(7n*BigInt(i));if(b<128)return q;}throw Error('oversized rank');}
  while(p<input.length) {
    const field=nat(),extra=Number(field%2n),n=extra?read():order,s=extra?read():order,rank=field/2n;
    if(n>21 || s>n || s<order)throw Error('arity');
    const perm=rank%2n?permUnrank(n,rank/2n):unrankIntervals(n,rank/2n);
    if(perm.length!==n||new Set(perm).size!==n)throw Error('decoded permutation');
    out.push(s);let word=0,bits=0;
    for(const v of perm.slice(0,s)){word|=v<<bits;bits+=5;while(bits>=8){out.push(word&255);word>>>=8;bits-=8;}}
    if(bits)out.push(word);
  }
  return Uint8Array.from(out);
}
