function countAntiPaths(n,u,projective) {
  const encode=(a,b,c,d)=>((a*n+b)*n+c)*n+d, norm=a=>(a%n+n)%n;
  function key(a,b,c,d){const pos=encode(a,b,c,d);return projective?Math.min(pos,encode(norm(-a),norm(-b),norm(-c),norm(-d))):pos;}
  const target=key(0,u,u,0), rotation=key(u,0,0,norm(-u)), plus=key(0,u,u,u), minus=key(0,u,u,norm(-u));
  const original=key(1,0,0,1), visited=new Set([original]);let current=new Map([[original,1]]);
  const wanted=new Map([[target,"target"],[rotation,"rotation"],[plus,"positive"],[minus,"negative"]]),out={};
  for(let d=0;current.size;d++){
    for(const [index,name] of wanted)if(current.has(index)){out[name]={distance:d,spellings:current.get(index)};wanted.delete(index);}
    if(wanted.size===0)break;
    const next=new Map();
    for(const [v,h] of current){let q=v;const D=q%n;q=Math.floor(q/n);const C=q%n;q=Math.floor(q/n);const B=q%n;const A=Math.floor(q/n);
      const choices=[key(B,norm(-A),D,norm(-C)),key(A,norm(A+B),C,norm(C+D)),key(A,norm(B-A),C,norm(D-C))];
      if(!projective) choices.push(key(norm(-B),A,norm(-D),C));
      for(const w of choices){if(!visited.has(w)){const v=(next.get(w)||0)+h;if(!Number.isSafeInteger(v))throw Error("count overflow");next.set(w,v);}}
    }
    for(const w of next.keys())visited.add(w);
    current=next;
  }
  if(wanted.size)throw Error("unreachable");
  return {n,u,projective,...out};
}

for (const [n,u] of [[10,3],[109,33]]) for(const projective of [false,true]) console.log(JSON.stringify(countAntiPaths(n,u,projective)));
