import { readFileSync } from 'node:fs';
function verify(report){const levels=[2,4,8,24,120,360,2520,27720,360360],initials=new Set,frequencies={};
 function isPrime(p){if(!Number.isInteger(p)||p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true;}
 for(const [X,end,pp]of report.certs){if(!Number.isInteger(X)||X<2||X>10000||initials.has(X)||pp.some(p=>!isPrime(p)))throw Error('parameter or prime');initials.add(X);frequencies[end]=(frequencies[end]||0)+1;
  if(!end){if(pp.length!==1||pp[0]%24!==11||(2*X*X+1)%pp[0])throw Error('density obstruction');continue;}
  if(!levels.includes(end))throw Error('period level');
  const data=pp.map(p=>{const x=X%p,seq=[1,x];let v=1,w=x,period=0;
   for(let i=1;i<=end;i++){[v,w]=[w,(2*x*w+v)%p];if(v===1&&w===x){period=i;break;}seq.push(w);}
   if(!period||end%period)throw Error('period');const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;return {p,period,h:seq,sq};});
  let prior=2,live=new Set([3]);for(const m of levels){if(m>end)break;const keep=new Set;
   for(const key of live){const a=Math.floor(key/prior),b=key%prior;for(let i=a;i<m;i+=prior)for(let j=b;j<m;j+=prior){let yes=true;
    for(const f of data){if(m%f.period)continue;if(!f.sq[(1+f.h[i%f.period]*f.h[j%f.period])%f.p]){yes=false;break;}}if(yes)keep.add(Math.min(i,j)*m+Math.max(i,j));}}
   live=keep;prior=m;if(!live.size)break;
  }
  if(live.size)throw Error('surviving indices X='+X);
 }
 if(initials.size!==9999)throw Error('coverage');
 return {verified:initials.size,frequencies};}
console.log(JSON.stringify(verify(JSON.parse(readFileSync(new URL('./equal-class-period-certificates.json',import.meta.url),'utf8')))));
