function audit(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const pow=n=>1n<<BigInt(n);
  const L=j=>(pow(j)-1n)*(pow(j)-2n)/6n;
  const D=j=>L(j)-(pow(j)-1n-BigInt(j));
  const cache=new Map();
  function gauss(m,d){if(d<0||d>m)return 0n;d=Math.min(d,m-d);let key=m+","+d;if(cache.has(key))return cache.get(key);let a=1n,b=1n;for(let i=0;i<d;i++){a*=pow(m-i)-1n;b*=pow(d-i)-1n}assert(a%b===0n,"gaussian integrality");let x=a/b;cache.set(key,x);return x}
  let overlapChecks=0,distributionChecks=0,sharpChecks=0,varianceChecks=0,ratioChecks=0;
  for(let d=3;d<=9;d++){
    for(let h=3;h<=d;h++){
      assert((L(h)-1n)*BigInt(d-2)<=(L(d)-1n)*BigInt(h-2),"L average");
      assert(D(h)*BigInt(d-2)<=D(d)*BigInt(h-2),"D average");ratioChecks+=2;
    }
    for(const extra of [0,1,2,5,10,20]){
      let m=2*d+5+Number((L(d)-1n+BigInt(d-3))/BigInt(d-2))+extra;
      let total=gauss(m,d),denom=gauss(m-2,d-2),M=L(m),l=L(d),sum=0n,condSum=0n,delta=0n,variance=0n;
      const lam=BigInt(m-2*d)-D(d)/BigInt(d-2)-(D(d)%BigInt(d-2)===0n?0n:1n);
      for(let h=0;h<=d;h++){
        let count=gauss(d,h)*gauss(m-d,d-h)*pow((d-h)**2);sum+=count;
        if(h>=2){
          const conditional=gauss(d-2,h-2)*gauss(m-d,d-h)*pow((d-h)**2);
          condSum+=conditional;delta+=count*pow(Number(L(h)));
          variance+=conditional*(pow(Number(D(h)))-1n);
          assert(count*M<=conditional*l*l*total/denom || count*M*denom<=conditional*l*l*total,"shared line union");
          if(h>=3){
            assert(conditional*pow((h-2)*(m-2*d+h))<=16n*denom,"quotient overlap");
            overlapChecks++;
          }
        }
      }
      assert(sum===total&&condSum===denom,"intersection counts");distributionChecks+=2;
      assert(delta*M<=4n*l*l*total,"sharp Janson");sharpChecks++;
      assert(variance*(pow(Number(lam))-1n)<=16n*denom,"variance bound");varianceChecks++;
    }
  }
  let seed=0xc0ffee12;
  function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
  function bits(n){let r=0n;for(let i=0;i<n;i+=32)r|=BigInt(rand())<<BigInt(i);return r&(pow(n)-1n)}
  function parity(x){let r=0;while(x){x&=x-1n;r^=1}return r}
  let templates=0,gaugeChecks=0,tetraChecks=0,editChecks=0,incidenceChecks=0;
  for(let m of [3,4,5]){
    const n=2**m, lines=[], map=new Map(),key=(x,y)=>[x,y,x^y].sort((a,b)=>a-b).join(",");
    for(let x=1;x<n;x++)for(let y=x+1;y<n;y++){let k=key(x,y);if(!map.has(k)){map.set(k,lines.length);lines.push(k.split(",").map(Number))}}
    const flats=new Map();
    for(let l of lines)for(let z=1;z<n;z++)if(!l.includes(z)){
      let a=[0,...l,...[0,...l].map(x=>x^z)].sort((x,y)=>x-y),k=a.join(",");
      if(flats.has(k))continue;
      let lm=0n;for(let i=1;i<a.length;i++)for(let j=i+1;j<a.length;j++)lm|=pow(map.get(key(a[i],a[j])));
      const tri=(x,y,z)=>pow(map.get(key(x^y,x^z)));
      let constraints=new Set();
      for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++)for(let l=k+1;l<8;l++){
        let p=tri(a[i],a[j],a[k])^tri(a[i],a[j],a[l])^tri(a[i],a[k],a[l])^tri(a[j],a[k],a[l]);
        if(p)constraints.add(p);
      }
      flats.set(k,{lm,cs:[...constraints]})
    }
    const H=[...flats.values()],M=lines.length,all=pow(M)-1n;
    assert(BigInt(H.length)===gauss(m,3),"flat enumeration");
    for(let trial=0;trial<(m===3?128:400);trial++){
      let t=m===3?BigInt(trial):bits(M),f=bits(n)&~1n,g=0n;
      for(let e=0;e<M;e++)if(parity(lines[e].reduce((a,x)=>a^pow(x),0n)&f))g|=pow(e);
      let edits=bits(M)&bits(M)&bits(M)&all;
      let degree=Array(M).fill(0),good=0,touched=0,survive=0;
      for(let h of H){
        let good0=h.cs.every(c=>{tetraChecks++;return parity(c&t)===0});
        let goodg=h.cs.every(c=>parity(c&(t^g))===0);
        assert(good0===goodg,"gauge invariance");gaugeChecks++;
        let good1=h.cs.every(c=>parity(c&(t^edits^g))===0);
        if(good0){
          good++;
          for(let e=0;e<M;e++)if(h.lm&pow(e))degree[e]++;
          if(h.lm&edits)touched++;else{assert(good1,"untouched good survives");survive++}
        }
        if(!(h.lm&edits)){assert(good0===good1,"untouched status");editChecks++}
      }
      assert(degree.reduce((a,b)=>a+b,0)===7*good,"incidence");
      assert(touched<=degree.reduce((a,b,e)=>a+((edits&pow(e))?b:0),0),"hit coverage");
      assert(survive===good-touched,"survivor count");incidenceChecks+=3;templates++;
    }
  }
  return {overlapChecks,distributionChecks,sharpChecks,varianceChecks,ratioChecks,templates,gaugeChecks,tetraChecks,editChecks,incidenceChecks};
}
console.log(JSON.stringify(audit()));
