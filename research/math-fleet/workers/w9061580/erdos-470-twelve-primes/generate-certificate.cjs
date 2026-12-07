// Generate the finite twelve-prime case tree from the checked runOdd routine.
function generateTwelve(run,budget=3500){
 const limit=10n**21n,top=10**21,declarations=[],blocks=[],cache=new Map();let next=0;
 const N=x=>x===top?'(10 ^ 21)':String(x),fsText=fs=>'['+fs.map(([p,e])=>'('+p+','+e+')').join(',')+']';
 const catalogue={range:0,node:0,exponent:0,computed:0,largest:0};
 const num=fs=>fs.reduce((a,[p,e])=>a*BigInt(p)**BigInt(e),1n);
 const sum=fs=>fs.reduce((a,[p,e])=>a*((BigInt(p)**BigInt(e+1)-1n)/(BigInt(p)-1n)),1n);
 function tail(p,r){let x=1n;for(let j=0;j<r;j++)x*=BigInt(p+2*j);return x;}
 function emit(type,proof,kind){const name='twelveCheck'+(++next);declarations.push('private theorem '+name+' : '+type+' :=\n  '+proof+'\n');catalogue[kind]++;return name;}
 function range(fs,p,stop,r){
  const key=JSON.stringify([fs,p,stop,r]);if(cache.has(key))return cache.get(key);
  const pre=fsText(fs),ty='RangeClosed (10 ^ 21) '+pre+' '+p+' '+N(stop)+' '+r;
  const result=run(fs,r,p,stop,budget);
  let rhs;
  if(result.ok===true){
    if(sum(fs)>=2n*num(fs))throw Error('nondeficient prefix used as range');
    if(r<2)throw Error('unsupported block size '+r);
    rhs='rangeF11_sound (K := 8192) (lg := 16) (by decide +kernel)';
    blocks.push({prefix:fs,remaining:r,first:p,stop,calls:result.calls});catalogue.computed++;catalogue.largest=Math.max(catalogue.largest,result.calls);
  }else if(p+2<stop){
    const a=range(fs,p,p+2,r),b=range(fs,p+2,stop,r);rhs='rangeClosed_append '+a+' '+b;
  }else{
    if(r<=2)throw Error('manual split reaches too few primes');
    const u=num(fs),t=tail(p+2,r-1);let e=1;const ns=[];
    while(u*BigInt(p)**BigInt(e)*t<limit){ns.push(node([...fs,[p,e]],p+2,r-1));e++;}
    let exp='nodeClosed_exp_of_size (fs := '+pre+') (q := '+p+') (E := '+e+') (P := '+(p+2)+') (r := '+(r-1)+') (by decide) (by decide +kernel)';
    for(let k=ns.length-1;k>=0;k--)exp='nodeClosed_exp_cons (fs := '+pre+') (q := '+p+') (E := '+(k+1)+') (P := '+(p+2)+') (r := '+(r-1)+') '+ns[k]+' ('+exp+')';
    const en=emit('∀ e, 0 < e → NodeClosed (10 ^ 21) ('+pre+' ++ [('+p+',e)]) '+(p+2)+' '+(r-1),exp,'exponent');
    rhs='rangeClosed_single (fs := '+pre+') (q := '+p+') (r := '+(r-1)+') (by decide) '+en;
  }
  const name=emit(ty,rhs,'range');cache.set(key,name);return name;
 }
 function node(fs,p,r){
  const ty='NodeClosed (10 ^ 21) '+fsText(fs)+' '+p+' '+r;let rhs;
  if(sum(fs)>=2n*num(fs))rhs='nodeClosed_of_nondeficient (by decide) (by decide +kernel)';
  else if(num(fs)*tail(p,r)>=limit)rhs='nodeClosed_of_size (by decide +kernel)';
  else rhs='nodeClosed_of_block (r := '+(r-1)+') '+range(fs,p,top,r);
  return emit(ty,rhs,'node');
 }
 const roots=[];for(let e=1;e<=17;e++){
  const fs=[[3,e]],bounds=[5,7,9,13,17,top],names=[];
  for(let j=0;j+1<bounds.length;j++)names.push(range(fs,bounds[j],bounds[j+1],11));
  let all=names.at(-1);for(let j=names.length-2;j>=0;j--)all='rangeClosed_append '+names[j]+' ('+all+')';
  roots.push(emit('RangeClosed (10 ^ 21) '+fsText(fs)+' 5 (10 ^ 21) 11',all,'range'));
 }
 let all='rangeClosed_exp_of_size (fs := []) (p := 3) (E := 18) (P := 5) (stop := 10 ^ 21) (r := 11) (by decide) (by decide +kernel)';
 for(let j=roots.length-1;j>=0;j--)all='rangeClosed_exp_cons (fs := []) (p := 3) (E := '+(j+1)+') (P := 5) (stop := 10 ^ 21) (r := 11) '+roots[j]+' ('+all+')';
 declarations.push('private theorem twelveRoots : ∀ e, 0 < e → RangeClosed (10 ^ 21) [(3,e)] 5 (10 ^ 21) 11 :=\n  '+all+'\n');
 return {declarations:declarations.join('\n'),blocks,catalogue};
}
module.exports={generateTwelve};
