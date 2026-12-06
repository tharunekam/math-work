import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function pinned(path,sha){const b=readFileSync(path);const h=createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(h!==sha)throw Error('wrong input: '+path);return JSON.parse(b);}
const local=pinned(process.argv[2],'04315d4c6fa6137e1b47037e54ed400424375c59');
const prefix=pinned(process.argv[3],'d80b6a4598cc959d560b4a284718f2bb6e9eadf2');
const scale=1n<<60n, oldUnit=670220511199830n, safeCap=272n;
const saved=18n*oldUnit-safeCap*scale/(4096n**2n);
const bonus=Number(saved*262144n/scale);
const primeList=["3","7","23","47","769","1103","2207","3167","127","383","1087","4481","119809","885503","1359361","5662847","6803327","19073614849","186812208641","11862575248703","4698167634523379875583"];
if(prefix.prefix.some(x=>JSON.stringify(x.recognized)!==JSON.stringify(primeList)))throw Error('prime catalogue');
const meta={ps:primeList,targets:prefix.prefix.map((r,k)=>local.binary_prefix_lower[k].map(b=>r.lower+64*(b-1112)-bonus))};
for(let parity=0;parity<2;parity++){
  const phase=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===parity)phase.push([h,g]);
  const totals=[];
  for(let j=0;j<meta.ps.length;j++){
    const p=BigInt(meta.ps[j]),f=[0n,1n];for(let i=2;i<1536;i++)f.push((f[i-1]+f[i-2])%p);
    const ar=new Uint32Array(262144),ids=new Map;let at=0,mx=0;
    for(const [h,g] of phase){const y=Array.from({length:128},(_,r)=>f[2*g+12*r]**2n%p);
     for(let i=0;i<128;i++)for(let z of y){z+=f[2*h+12*i];if(z>=p)z-=p;let id=j<3?Number(z):ids.get(z);
       if(id===undefined){id=ids.size;ids.set(z,id)}ar[at++]=id;mx=Math.max(mx,id);}}
    if(at!==262144)throw Error('size');
    writeFileSync('p-'+parity+'-'+j+'.bin',Buffer.from(ar.buffer));totals.push(mx+1);
  }
  writeFileSync('p-'+parity+'-meta.txt',totals.join(' ')+'\n'+meta.targets[parity].join(' ')+'\n');
}
