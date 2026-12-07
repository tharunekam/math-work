import {readFileSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function coefficientCharts(seeds,cap){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function primes(n){const f=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){if(n%p)continue;f.push(p);while(n%p===0)n/=p;}if(n>1)f.push(n);return f;}
 const set=new Set(),ratios=new Set();
 for(const seed of seeds){
  const [A,B,C]=seed.map(BigInt),v=C*(B-A),w=B*(C-A),h=gcd(v,w),q=w/h;
  const pf=[...new Set([C,B-A,B,C-A,A,C-B].flatMap(x=>primes(Number(x))))];
  for(const p of [v/h,q-v/h]){
   if(ratios.has(p+'/'+q))throw Error('repeated oriented shape');ratios.add(p+'/'+q);
   const k=q-p,fac=new Map();let left=p*q;
   for(const r of pf){let ex=0;while(left%BigInt(r)===0n){ex++;left/=BigInt(r);}if(ex)fac.set(r,ex);}
   if(left!==1n)throw Error('incomplete shape factors');
   for(let a0=1;a0<=cap;a0++){
    const a=BigInt(a0),f=new Map(fac);let u=a0;
    for(const r of primes(a0))while(u%r===0){u/=r;f.set(r,(f.get(r)||0)+2);}
    const pairs=[...f],n=p*q*a*a;
    function visit(i,d){
     if(d>=p*a)return;
     if(i===pairs.length){
      const e=n/d;if((q*a-d)%k||(e-p*a)%k)return;
      const b=(q*a-d)/k,c=(e-p*a)/k;
      if(b>a&&c>b&&gcd(gcd(a,b),c)===1n){
       if(c*(b-a)*q!==b*(c-a)*p)throw Error('shape mismatch');
       set.add([a,b,c].join('/'));
      }return;
     }
     const [r,e]=pairs[i],bp=BigInt(r);for(let j=0;j<=e&&d<p*a;j++,d*=bp)visit(i+1,d);
    }
    visit(0,1n);
   }
  }
 }return set;
}

export function checkTwists(data,solve=genericCover){
 const expected=[[429,686,68,[409,8,0,0,0,12]],[317,638,140,[272,12,2,0,31]]];
 const seen=new Set(),output=[];
 for(const [i,g] of data.groups.entries()){
  if(g.seeds.length!==[12,33][i]||g.firstCoefficientCap!==[64,32][i])throw Error('source domain');
  const chart=coefficientCharts(g.seeds,g.firstCoefficientCap);
  const dist=Array(expected[i][3].length).fill(0);let classes=0,marks=0;
  for(const rec of g.fibers){
   const key=rec.abc.join('/');if(!chart.delete(key)||seen.has(key))throw Error('unexpected chart '+key);seen.add(key);
   const r=solve(rec.abc);if(JSON.stringify(r)!==JSON.stringify(rec))throw Error('fiber mismatch '+key);
   for(const [v,w] of r.marks){
    const x=BigInt(v),y=BigInt(w);
    if(x<=0n||y<=0n||y*y!==r.abc.reduce((a,c)=>a*(1n+BigInt(c)*x),1n))throw Error('point '+key);
   }
   dist[r.marks.length]++;classes+=r.classes.length;marks+=r.marks.length;
  }
  if(chart.size)throw Error('unvisited charts');
  const actual=[g.fibers.length,classes,marks,dist];if(JSON.stringify(actual)!==JSON.stringify(expected[i]))throw Error('totals');
  output.push(actual);
 }
 return output;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const path=fileURLToPath(new URL('./fixed-j-smallest-coefficient.json',import.meta.url));
 console.log(JSON.stringify(checkTwists(JSON.parse(readFileSync(path,'utf8')))));
}
