'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
const ledger=require('./terminal-congruence-covers-1301-1340.json');
function primes(n){const v=[];for(let p=2;p<=n;p++)if(n%p===0){v.push(p);while(n%p===0)n/=p;}return v;}
function check(){
 const rows=[];let groupElements=0,terminal=0;
 for(let lo=1301;lo<=1331;lo+=10){
   const packet=JSON.parse(fs.readFileSync(path.join(__dirname,'signed-row-fibers-'+lo+'-'+(lo+9)+'.json'),'utf8'));
   const bytes=zlib.gunzipSync(Buffer.from(packet.gzip_base64,'base64'));if(crypto.createHash('sha256').update(bytes).digest('hex')!==packet.sha256)throw Error('checksum');
   for(const line of bytes.toString().trim().split('\n')){
     const r=JSON.parse(line),s=r.signed,n=r.n,idx=rows.length;
     if(n!==1301+idx||packet.levels[idx%10]!==n||r.violation!==null)throw Error('coverage');
     let order=BigInt(n)**3n;const ps=primes(n);for(let p of ps){let q=BigInt(p)**2n;order=order/q*(q-1n);}
     const k=s.indexOf(Math.max(...s)),sum=x=>x.reduce((a,b)=>a+b,0),X=r.terminal;
     if(Number(order)!==r.order||sum(s)!==r.order||sum(r.projective)*2!==r.order||X.length!==s.at(-1)||new Set(X.map(v=>v.join())).size!==X.length||r.translation_distances.length!==n||r.rotated_translation_distances.length!==n)throw Error('cardinalities');
     if(s.some((v,i)=>i>0&&(i<=k?v<s[i-1]:v>s[i-1])))throw Error('original ranks');
     if(X.some(([a,b,c,d])=>((a*d-b*c)%n+n)%n!==1))throw Error('determinant');
     const [level,size,kind,m,form,t,tau]=ledger.rows[idx];if(level!==n||size!==X.length||n%m!==0||m<7)throw Error('witness modulus');
     const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);if(form.reduce(gcd,m)!==1)throw Error('primitive');
     const residues=new Set(X.map(x=>{let v=x.reduce((a,b,i)=>a+b*form[i],0);return (v%m+m)%m;}));
     if(kind==='affine'){if([...residues].some(v=>v!==t&&v!==(m-t)%m))throw Error('affine cover');}
     else if(kind==='three-traces'){
       const det=form[0]*form[3]-form[1]*form[2];if(!ps.includes(m)||m<11||!t||(tau*t*t-det)%m||[-1,-2,-4,-6,0].some(x=>(tau-x)%m===0)||[...residues].some(v=>v!==0&&v!==t&&v!==m-t))throw Error('trace cover');
     }else throw Error('unknown witness');
     groupElements+=r.order;terminal+=X.length;rows.push(n);
   }
 }
 if(rows.length!==ledger.count||groupElements!==ledger.groupElements||terminal!==ledger.terminal)throw Error('interval');
 return {levels:rows.length,groupElements,terminal};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={check};
