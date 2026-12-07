// Independent exact replay: no primary CRT solver or distance formula.
const key=p=>p.join(',');
function sq(p,q){let [x,y]=p.map(BigInt),[u,v]=q.map(BigInt);return x*x+y*y+u*u+v*v-2n*(x*u+y*v)}
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function audit(d,inputs){
 let pairChecks=0,primeTests=0,anchorChecks=0,rigidFull=0,failed=0,optDecisions=0,origPairChecks=0;
 for(let s of d.rigidScopes){
  let base=s.name.split('-delete-mod-')[0],mod=Number(s.name.split('-delete-mod-')[1]),j=inputs[base];
  let keep=p=>!mod||(p[0]*37+p[1]*19)%mod!==0;
  let A=j.a.filter(keep),B=j.b.filter(keep),all=A.concat(B),color=new Map(A.map(p=>[key(p),0]).concat(B.map(p=>[key(p),1])));
  let sourcePalette=new Set;for(let a of A)for(let b of B){sourcePalette.add(Number(sq(a,b)));origPairChecks++}
  if(!mod){let listed=j.spectrum||j.squared;if(listed.length!==sourcePalette.size||listed.some(x=>!sourcePalette.has(x)))throw Error('original palette')}
  let origins=0;for(let p of all){let ok=true;for(let dx=0;dx<3;dx++)for(let dy=0;dy<3;dy++){let c=color.get(key([p[0]+dx,p[1]+dy]));if(c===undefined||c!==(color.get(key(p))+dx+dy)%2)ok=false}if(ok)origins++;}
  if(origins!==s.seedOrigins)throw Error('origins');
  if(!origins){if(s.certified!==0)throw Error('no seed');failed++;continue;}
  let seed=s.seed,known=new Set(seed.map(key)),i=0;
  if(seed.length!==9||known.size!==9)throw Error('seed size');let x=Math.min(...seed.map(p=>p[0])),y=Math.min(...seed.map(p=>p[1])),c=color.get(key([x,y]));for(let dx=0;dx<3;dx++)for(let dy=0;dy<3;dy++){let z=key([x+dx,y+dy]);if(!known.has(z)||color.get(z)!==(c+dx+dy)%2)throw Error('seed');}
  for(let r of s.rounds){
   if(known.size!==r.knownBefore)throw Error('round');
   let labels=new Set;for(let a of A)if(known.has(key(a)))for(let b of B)if(known.has(key(b)))labels.add(sq(a,b));
   if(labels.size!==r.knownPalette)throw Error('labels');
   let pending=new Set;
   for(let t=0;t<r.added;t++){
    let e=s.cert[i++],p=e.p,[u,v,w]=e.t,z=key(p);if(known.has(z)||pending.has(z)||!color.has(z))throw Error('target');
    let determinant=u[0]*v[1]+v[0]*w[1]+w[0]*u[1]-u[0]*w[1]-w[0]*v[1]-v[0]*u[1];
    if(!determinant)throw Error('collinear');
    for(let a of e.t){if(!known.has(key(a))||color.get(key(a))===color.get(z)||!labels.has(sq(p,a)))throw Error('anchor');anchorChecks++;}
    pending.add(z);
   }
   for(let z of pending)known.add(z);
  }
  if(known.size!==s.certified||i!==s.cert.length||known.size!==all.length)throw Error('certificate incomplete');rigidFull++;
 }
 for(let s of d.liftScopes.concat(d.optimumScopes)){
  let m=s.n,b=BigInt(s.b),c=BigInt(s.c),A=[],B=[];
  for(let j=0;j<m;j++){let x=BigInt(j);A.push([x,j%2?b+c:0n]);B.push([x,j%2?b:c]);}
  if(new Set(A.concat(B).map(key)).size!==2*m)throw Error('distinct');
  let hist=new Map;for(let p of A)for(let q of B){let d=sq(p,q);if(d<=0n)throw Error('positive');hist.set(d,(hist.get(d)||0)+1);pairChecks++;}
  if(hist.size!==s.K||[...hist.keys()].reduce(gcd,0n).toString()!==s.gcd||s.palette.length!==hist.size||s.palette.some(([d,n])=>hist.get(BigInt(d))!==n))throw Error('histogram');
  if(s.blocks.length){
    let P=1n,Pb=1n,Pc=1n;
    for(let block of s.blocks){
      for(let i=0;i<block.length;i++){let p=block[i];if(p%4!==1||p<=m)throw Error('prime range');for(let f=2;f*f<=p;f++)if(p%f===0)throw Error('not prime');let bp=BigInt(p);if(P%bp===0n)throw Error('duplicate');P*=bp;if(i%2)Pb*=bp;else Pc*=bp;}
      for(let value of hist.keys()){let hit=false;for(let p of block){primeTests++;if(value%BigInt(p)===0n)hit=true;}if(!hit)throw Error('cover');}
    }
    if(P.toString()!==s.period||Pb.toString()!==s.Pb||Pc.toString()!==s.Pc||b+c!==BigInt(s.height)||10n**BigInt(s.savingDigits)*(b+c)>P||c%2n!==1n||s.gcd!=='1'||s.K!==m)throw Error('CRT height');
  }else{
    let max=0;for(let t=-((m-1)**2);t<=(m-1)**2;t++){if(t===-1||t%2===0)continue;let cnt=0;for(let v=1;v<=2*m-2;v+=2){if(t%v)continue;let u=t/v,k=(v+u)/2,l=(v-u)/2;optDecisions++;if(Number.isInteger(k)&&Number.isInteger(l)&&k>=1&&k<m&&k%2===1&&l>=0&&l<m&&l%2===0)cnt++;}if(cnt>max)max=cnt;}
    if(max!==s.maxCollision||m-max!==s.K)throw Error('global optimum '+m);
  }
 }
 return {pairChecks,primeTests,anchorChecks,rigidFull,failed,optDecisions,origPairChecks};
}
if(typeof require!=='undefined'&&typeof module!=='undefined'&&require.main===module){const fs=require('fs'),[r,...names]=process.argv.slice(2);console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(r,'utf8')),Object.fromEntries(names.map(name=>[name.split('/').pop(),JSON.parse(fs.readFileSync(name,'utf8'))]))),null,2));}
