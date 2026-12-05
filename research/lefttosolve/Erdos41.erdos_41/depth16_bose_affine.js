function boseClass(p,e,n) {
  const q=p**e,deg=3*e,field=q**3,mod=field-1,first=p**(deg-1);
  const add=(a,b)=>{if(p===2)return a^b;let r=0,w=1;while(a||b){r+=((a%p+b%p)%p)*w;a=Math.floor(a/p);b=Math.floor(b/p);w*=p;}return r};
  function neg(a){if(p===2)return a;let r=0,w=1;while(a){r+=((p-a%p)%p)*w;a=Math.floor(a/p);w*=p;}return r}
  const lg=new Int32Array(field),exp=new Int32Array(mod);
  let primitive,probes=0;
  for(let c=1;c<field;c++){if(c%p===0)continue;probes++;
    const table=[0],tail=neg(c);for(let j=1;j<p;j++)table.push(add(table.at(-1),tail));
    let a=1,k=0;
    do{exp[k]=a;lg[a]=k;k++;a=add((a%first)*p,table[Math.floor(a/first)]);}while(a!==1&&k<mod);
    if(k===mod&&a===1){primitive=c;break;}
  }
  if(primitive===undefined)throw Error('no field');
  const base=[0,...Array.from({length:q-1},(_,i)=>exp[i*(mod/(q-1))])];
  const gen=exp[1],gen2=exp[2],gcd=(a,b)=>b?gcd(b,a%b):a;
  const units=[];for(let u=1;u<mod;u++)if(gcd(u,mod)===1)units.push(u);
  let bp=1e9,bq=1,best=null,meta=null,configs=0;
  let checked=0;
  for(let direction=0;direction<=q;direction++){
    const v=base[direction],theta=direction===q?gen2:add(gen,v?exp[(lg[v]+2)%mod]:0);
    const logs=base.map(a=>lg[add(theta,a)]);
    const verify=new Set();for(let i=0;i<q;i++)for(let j=i;j<q;j++)for(let k=j;k<q;k++){const v=(logs[i]+logs[j]+logs[k])%mod;if(verify.has(v))throw Error('seed is not cyclic B3');verify.add(v);}checked+=verify.size;
    const row=new Float64Array(q);const D=Array.from({length:n},(_,i)=>(i+1)**3);
    for(const u of units){for(let i=0;i<q;i++)row[i]=(u*logs[i])%mod;row.sort();configs+=q;
      for(let i=0;i<q;i++){
        let P=0,Q=1,k=1;
        for(;k<n;k++){const val=(i+k<q?row[i+k]:row[i+k-q]+mod)-row[i];
          if(val*bq>=bp*D[k])break;if(val*Q>P*D[k]){P=val;Q=D[k];}}
        if(k!==n)continue;
        const d=gcd(P,Q);bp=P/d;bq=Q/d;meta={direction,multiplier:u,origin:row[i]};best=Array.from({length:n},(_,k)=>(i+k<q?row[i+k]:row[i+k-q]+mod)-row[i]);
      }
    }
  }
  const proof=new Set();for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){const x=best[i]+best[j]+best[k];if(proof.has(x))throw Error('non-B3 witness');proof.add(x)}
  return {p,e,q,n,mod,primitive_tail:primitive,monic_degree:deg,probes,unit_count:units.length,origins:configs,seed_triples_checked:checked,price:[bp,bq],row:best,parameters:meta};
}

if (typeof require!=="undefined" && require.main===module) {
  const [p,e,n]=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(boseClass(p,e,n||16)));
}
