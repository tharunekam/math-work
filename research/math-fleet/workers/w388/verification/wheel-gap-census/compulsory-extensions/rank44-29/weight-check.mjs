function obtainWeights(phase,passes=50,tries=3){
  const W=307,forced=[3,5,7,11,13,17,19],D=256,stock=[],privateSites=forced.map(()=>[]);
  for(let x=1;x<=W;x++){
    let cs=[];for(let i=0;i<forced.length;i++)if((phase+x)%forced[i]===0)cs.push(i);
    if(!cs.length)stock.push(x);else if(cs.length===1)privateSites[cs[0]].push(x);
  }
  if(privateSites.some(a=>a.length<2))return {kind:'forced-private'};
  const groups=[];
  for(let p=23;p<W;p+=2){if(p===29)continue;let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(!ok)continue;
    let indices=Array.from({length:p},()=>[]);stock.forEach((x,i)=>indices[x%p].push(i));
    let allowed=indices.map((v,r)=>v.length>=2&&privateSites.every(s=>s.filter(x=>x%p!==r).length>=2));
    const members=indices.filter((s,r)=>allowed[r]);
    if(p===23&&!members.length)return {kind:'compulsory-23-blocked'};
    if(members.length)groups.push({p,members});
  }
  if(!groups.length)throw Error('missing compulsory class');
  let bestMargin=-100000,bestRecord=null;const k=stock.length;
  for(let attempt=1;attempt<=tries;attempt++){
    let seed=(1+31*attempt+phase)>>>0;
    const random=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};
    const w=new Int16Array(k).fill(D/2),inc=Array.from({length:k},()=>[]);
    function updateMax(r){let a=0,b=0,which=-1;for(let j=0;j<r.sums.length;j++){let t=r.sums[j];if(t>a){b=a;a=t;which=j;}else if(t>b)b=t;}r.a=a;r.b=b;r.which=which;}
    const rows=groups.map(({p,members})=>{let r={p,sums:members.map(c=>c.length*D/2)};updateMax(r);for(let j=0;j<members.length;j++)for(const s of members[j])inc[s].push([r,j]);return r;});
    function put(i,newWeight){const d=newWeight-w[i];if(!d)return;w[i]=newWeight;for(const [r,j]of inc[i]){const old=r.sums[j];r.sums[j]+=d;if(r.which===j||old>=r.b||r.sums[j]>=r.b)updateMax(r);}}
    function margin(){let m=w.reduce((a,b)=>a+b,0)-36*D;for(const r of rows)m-=r.p===23?r.a-D:Math.max(0,r.a-D);return m;}
    const order=Array.from({length:k},(_,i)=>i);
    for(let it=0;it<passes;it++){
      for(let j=k-1;j>0;j--){const n=random()%(j+1);[order[j],order[n]]=[order[n],order[j]];}
      for(const i of order){
        let a=D,b=D;
        for(const [r,j]of inc[i]){const other=j===r.which?r.b:r.a;
          const th=Math.max(r.p===23?0:D,other)-r.sums[j]+w[i];
          if(th<a){b=a;a=th;}else if(th<b)b=th;}
        a=Math.max(0,a);b=Math.max(a,b);
        put(i,it%4===0?a:it%4===1?b:it%4===2?((a+b)>>1):a+random()%(b-a+1));
      }
      const v=margin();if(v>bestMargin){bestMargin=v;bestRecord=Array.from(w);}
      if(v>0)return {kind:'weights',scale:D,margin:v,weights:Array.from(w)};
      if(it%8===7)for(let n=0;n<k/12;n++)put(random()%k,random()%(D+1));
    }
  }
  return {kind:'unresolved',bestMargin};
}
function verifyWeights(phase,res){
  const fixed=[3,5,7,11,13,17,19],S=[],claims=fixed.map(()=>[]);
  for(let x=1;x<=307;x++){let f=fixed.filter(p=>(phase+x)%p===0);if(f.length===0)S.push(x);if(f.length===1)claims[fixed.indexOf(f[0])].push(x);}
  if(res.kind==='forced-private')return claims.some(list=>list.length<2);
  if(res.kind==='unresolved')return false;
  if(res.kind==='weights'&&(S.length!==res.weights.length||res.weights.some(w=>w<0||w>res.scale||!Number.isInteger(w))))throw Error('weights');
  let margin=res.kind==='weights'?res.weights.reduce((a,b)=>a+b,0)-36*res.scale:0;
  for(let q=23;q<307;q+=2){if(q===29)continue;let prime=true;for(let d=2;d*d<=q;d++)if(q%d===0)prime=false;if(!prime)continue;
    let best=-1;
    for(let r=0;r<q;r++){
      const matches=[];for(let i=0;i<S.length;i++)if(S[i]%q===r)matches.push(i);
      if(matches.length<2||claims.some(list=>list.reduce((n,x)=>n+Number(x%q!==r),0)<2))continue;
      if(res.kind==='weights')best=Math.max(best,matches.reduce((n,i)=>n+res.weights[i],0));else best=1;
    }
    if(q===23&&res.kind==='compulsory-23-blocked')return best<0;
    if(q===23&&best<0)throw Error('use empty class certificate');
    margin-=q===23?best-res.scale:Math.max(0,best-res.scale);
  }
  return margin>0&&margin===res.margin;
}
for (const s of process.argv.slice(2)){const phase=Number(s);const result=obtainWeights(phase);if(result.kind!=='unresolved'&&!verifyWeights(phase,result))throw Error('certificate mismatch');console.log(JSON.stringify({phase,...result}));}
