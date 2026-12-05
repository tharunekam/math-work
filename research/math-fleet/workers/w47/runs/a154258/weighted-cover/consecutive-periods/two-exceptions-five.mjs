// node two-exceptions-five.mjs five-seven-mixed-primitive-parts.json exceptional-periods-refined.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
const S=1n<<72n;
const ceil=(a,b)=>(a+b-1n)/b;
function check(ok,msg){if(!ok)throw Error(msg)}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function cost(Q,p){
 let a=0n,b=16n*S;while(a+1n<b){const c=(a+b)/2n;if(c**3n*Q**4n>=864n*S**3n)b=c;else a=c}
 const s=ceil(48n*S,p),m=s>b?s:b,lin=ceil(2n*S,Q);return m<lin?m:lin;
}
function fib(n){let a=0n,b=1n;while(n-->0)[a,b]=[b,a+b];return a}
function count(rem,B){let n=0;while(rem>=B){n++;rem/=B}return n}
function compressedPeak(Q,p,bits=17){
 const f=[0n,1n],size=2**bits,mask=size-1,mb=BigInt(mask);
 for(let i=2;i<=12*Q;i++)f.push((f[i-1]+f[i-2])%p);
 const vals=kind=>{const ids=[],lists=[],catalog=new Map;for(let h=0;h<6;h++){
 const a=new Uint32Array(Q);for(let k=0;k<Q;k++){const z=f[2*h+12*k];a[k]=Number((kind?(z*z)%p:z)&mb)}a.sort();
 const s=a.join(',');let id=catalog.get(s);if(id===undefined){id=lists.length;catalog.set(s,id);lists.push(a)}ids.push(id)
 }return {ids,lists}};
 const x=vals(0),y=vals(1),out=[];let max=0;
 for(const xx of x.lists){const rr=[];for(const yy of y.lists){const hist=new Uint32Array(size);for(let i=0;i<xx.length;i++){const a=xx[i];for(let j=0;j<yy.length;j++)hist[(a+yy[j])&mask]++}
 let high=0,sh=Number(p&mb);for(let i=0;i<size;i++){const v=hist[i]+hist[(i+sh)&mask];if(v>high)high=v}rr.push(high);if(high>max)max=high
 }out.push(rr)}
 return {xi:x.ids,yi:y.ids,compressed:out,peak:max};
}function remainingFive(row,prior){const D=row.true_period;let rem=BigInt(row.residual);const pieces=[];
 for(const item of prior.details){const p=BigInt(item.piece);while(rem%p===0n)rem/=p;if(!item.certified)pieces.push(p)}
 if([2,6].includes(row.multiplier)){const f=fib(D/10),g=gcd(rem,5n*f*f+5n*f+1n);pieces.push(g,rem/g)}else pieces.push(rem);
 return pieces.filter(x=>x>1n);
}
function extendQuinary(row,prior,bits){
 const D=row.true_period,Q=BigInt(5**row.j),B=2**bits,B0=row.trial_cutoff+1,pieces=remainingFive(row,prior);
 if(!pieces.length)return null;
 const small=[];for(let a=2;a<=400;a++)if(!small.some(p=>a%p===0))small.push(a);
 const first=Math.max(1,Math.ceil((B0-1)/D)),last=Math.floor((B-1)/D),accepted=pieces.map(_=>[]);let checks=0;
 // All q=5 exact-period primes are in the split progression 1 mod D.
 const steps=small.filter(p=>D%p!==0).map(p=>{let k=0;while((D%p*k+1)%p!==0)k++;return [p,k]});
 const size=1<<19;for(let lo=first;lo<=last;lo+=size){const len=Math.min(size,last-lo+1),bad=new Uint8Array(len);
  for(const [p,k] of steps){let i=(k-(lo%p)+p)%p;for(;i<len;i+=p)bad[i]=1}
  for(let i=0;i<len;i++)if(!bad[i]){const n=BigInt(1+D*(lo+i));checks++;for(let k=0;k<pieces.length;k++)if(pieces[k]%n===0n)accepted[k].push(String(n))}
 }
 let saving=0n;const trace=[];
 for(let i=0;i<pieces.length;i++){const n=pieces[i],old=count(n,BigInt(B0));let rem=n,charge=0n;
 for(const str of accepted[i]){const p=BigInt(str);charge+=cost(Q,p);while(rem%p===0n)rem/=p;}
 const newcap=count(rem,BigInt(B+1));charge+=BigInt(newcap)*cost(Q,BigInt(B+1));
 const before=BigInt(old)*cost(Q,BigInt(B0)),delta=before>charge?before-charge:0n;saving+=delta;
 trace.push({digits:String(n).length,old_quota:old,accepted:accepted[i],new_quota:newcap,saving:String(delta)})}
 return {D,Q:String(Q),B,B0,first,last,checks,trace,saving:String(saving)}
}function powerState(k,p){let a=0n,b=1n;for(const s of k.toString(2)){const c=a*(2n*b-a+p)%p,d=(a*a+b*b)%p;if(s==='0'){a=c;b=d}else{a=d;b=(c+d)%p}}return a===0n&&b===1n}
function fiveScan(j,bits=22){const q=5,Q=q**j,B=Q*2**bits,small=[];
 if(!Number.isSafeInteger(B))throw Error('inadmissible floating range');
 for(let f=2;f<=400;f++){if(!small.some(x=>f%x===0))small.push(f)}
 const rows=[];for(const m of [1,3])for(const v of [1,2]){const D=(2**v)*m*Q,seqs=v===1?[D+1]:[D+1,D/2-1];
 for(const start of seqs){const nmax=Math.floor((B-start)/D),blocked=new Uint8Array(nmax+1);
 for(const f of small)if(D%f!==0){let n=0;while((start%f+(D%f)*n)%f!==0)n++;for(;n<=nmax;n+=f)blocked[n]=1}
 let tested=0;const hits=[];for(let k=0;k<=nmax;k++){if(blocked[k])continue;const mask=start+D*k,split=mask%5===1||mask%5===4;if((start===D+1)!==split)continue;tested++;if(powerState(D,BigInt(mask)))hits.push(String(mask))}
 rows.push({D,start,candidates:nmax+1,tested,hits});
 }}
 const k=(20n+21n*BigInt(Q-Q/q))/(5n*BigInt(BigInt(B).toString(2).length-1));let charge=k*cost(BigInt(Q),BigInt(B));
 for(const row of rows)for(const p of row.hits)charge+=cost(BigInt(Q),BigInt(p));
 return {j,Q,B,rows,k:String(k),charge:String(charge)}
}function run(table,refined,original){
 const base=refined.quinary,spec=original.q57.find(x=>x.q===5),prefixes=[],rescans=[],extension=[];let survive=BigInt(base.survive);
 for(const row of table.items.filter(x=>x.q===5&&x.j>=4)){
 const previous=base.rows.find(y=>y.D===row.true_period);check(BigInt(previous.saving)>0n,'earlier slot was not replaced');
 const Q=5**row.j,primes=[...row.explicit_primes,...previous.details.filter(z=>z.certified).map(z=>z.piece)];
 for(const s of primes){
 const p=BigInt(s),matrix=compressedPeak(Q,p),price=ceil(BigInt(matrix.peak)*S,BigInt(Q*Q)),old=cost(BigInt(Q),p);
 const gain=old>price?old-price:0n;survive+=gain;prefixes.push({D:row.true_period,Q,p:s,...matrix,saving:String(gain)});
 }
 const reprice=extendQuinary(row,previous,38);if(reprice){survive+=BigInt(reprice.saving);extension.push(reprice)}
 }
 for(let j=6;j<=15;j++){const Q=BigInt(5**j),bits=Math.min(22,52-Q.toString(2).length);
 const scan=fiveScan(j,bits),old=j<=10?BigInt(spec.middleTrace.find(x=>x[0]===j)[2]):BigInt(spec.general.find(x=>x[0]===j)[1]);
 const delta=old-BigInt(scan.charge);const gain=delta>0n?delta:0n;survive+=gain;rescans.push({...scan,saving:String(gain)});
 }
 check(survive*25n>4n*S,'shared 25-primary exclusion');
 check((survive-BigInt(base.survive))*1000n>55n*S,'private two-digit margin');
 return {scale:String(S),prior:base.survive,survive:String(survive),prefixes,extension,rescans};
}
const data=process.argv.slice(2).map(p=>JSON.parse(readFileSync(p,'utf8')));console.log(JSON.stringify(run(...data),null,2));
