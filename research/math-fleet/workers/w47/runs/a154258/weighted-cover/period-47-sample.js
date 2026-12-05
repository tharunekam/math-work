function fibPair(n,p) {if(!n)return [0,1]; const [a,b]=fibPair(Math.floor(n/2),p);const c=a*((2*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
function qdiv(p,q){const n0=p===5?20:(p%5===1||p%5===4)?p-1:2*(p+1);const periodWitness=fibPair(n0,p);if(periodWitness[0]!==0||periodWitness[1]!==1)throw Error("period multiple");if(n0%q)return false;let m=n0;while(m%q===0)m/=q;const [a,b]=fibPair(m,p);return a!==0||b!==1;}
function scan(H,qs) {
 const f=[1,2];while(f[f.length-1]<H)f.push(f[f.length-1]+f[f.length-2]);const shifts=[new Set(),new Set()];
 for(const s of f)for(const t of f){const a=s+t*t;if(a<=H &&(s%2||t%2))shifts[1-a%2].add(a);}
 const ss=shifts.map(t=>[...t].sort((a,b)=>a-b));const comp=new Uint8Array(H+1);
 for(let i=2;i*i<=H;i++)if(!comp[i])for(let j=i*i;j<=H;j+=i)comp[j]=1;
 const ts=qs.map(q=>({q,qualified:[[],[]],other:[[],[]]}));let primeCount=0;
 for(let p=3;p<=H;p+=2)if(!comp[p]){
  primeCount++;
  const best=ss.map(arr=>{const m=new Map();let v=1;for (const s of arr){const r=s%p,c=(m.get(r)||0)+1;m.set(r,c);v=Math.max(v,c);}return v;});
  if(best[0]===1&&best[1]===1)continue;
  for(const t of ts){const pool=qdiv(p,t.q)?t.qualified:t.other;for(let i=0;i<2;i++)if(best[i]>1)pool[i].push([best[i],p]);}
 }
 const results=[];
 for(const t of ts){const q=t.q;const M=Math.ceil(q*q/Math.floor((4*q+8)/3));
  if(M>35){results.push({q,M,eliminatedByTrace:true});continue;}
  for(let i=0;i<2;i++){
   const order=(a,b)=>b[0]-a[0]||a[1]-b[1],g=t.qualified[i].sort(order),b=t.other[i].sort(order);
   const gains=[[...g,...Array.from({length:35},()=>[1,null])],[...b,...Array.from({length:35},()=>[1,null])]].map(y=>y.map(x=>x[0]));
   const rows=[];for(let bad=0;bad<=35-M;bad++){const cap=gains[0].slice(0,35-bad).reduce((a,b)=>a+b,0)+gains[1].slice(0,bad).reduce((a,b)=>a+b,0);rows.push(cap);}
   results.push({q,M,side:i,points:ss[i].length,upper:Math.max(...rows),bestByBad:rows,largeGood:g.slice(0,8),largeOther:b.slice(0,3)});
  }
 }
 return {height:H,oddPrimes:primeCount,results};
}
if (typeof module!=="undefined" && require.main===module) process.stdout.write(JSON.stringify(scan(100000,[47]),null,2)+"\n");
