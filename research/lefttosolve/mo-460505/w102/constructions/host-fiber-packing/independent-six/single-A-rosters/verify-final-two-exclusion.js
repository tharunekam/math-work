(function verifyFinalSix(log) {
  const P=Array.from({length:7},(_,i)=>3**i), A=P.slice(0,6);
  const V=Array.from({length:2187},(_,i)=>P.map(q=>Math.floor(i/q)%3));
  const encode=x=>x.reduce((s,v,j)=>s+v*P[j],0);
  const neg=V.map(x=>encode(x.map(v=>(3-v)%3)));
  const can=V.map((_,i)=>Math.min(i,neg[i]));
  const pts=can.map((v,i)=>v===i&&i>0?i:0).filter(Boolean);
  const bits=Array.from({length:2187},(_,i)=>1n<<BigInt(i));
  const mask=xs=>{let z=0n;for(const i of xs)z|=bits[i];return z;};
  const has=(b,x)=>(b&bits[x])!==0n;
  const intersects=(a,b)=>(a&b)!==0n;
  const subset=(a,b)=>(a&~b)===0n;
  const one=x=>x!==0n&&(x&(x-1n))===0n;
  const plus=(a,b)=>{let s=0;for(let j=0;j<7;j++)s+=((V[a][j]+V[b][j])%3)*P[j];return s;};
  const sec=(a,b)=>[can[plus(a,b)],can[plus(a,neg[b])]];
  const sm=(a,b)=>mask(sec(a,b));
  const plane=(a,b,c)=>{
    let s=new Set();for(const x of [0,a,neg[a]])for(const y of [0,b,neg[b]])for(const z of [0,c,neg[c]])s.add(can[plus(plus(x,y),z)]);
    s.delete(0);return [...s].sort((a,b)=>a-b);
  };
  function* choose(s,k,start=0,pre=[]){if(!k){yield pre;return;}for(let i=start;i<=s.length-k;i++)yield* choose(s,k-1,i+1,[...pre,s[i]]);}
  const pairs=s=>choose(s,2);
  function cap(s){let q=mask(s);for(const [a,b] of pairs(s))if(intersects(q,sm(a,b)))return false;return true;}
  const uniq=s=>[...new Set(s)];
  function match(s){if(!s.length)return [[]];let a=s[0],r=s.slice(1),o=[];for(let b of r)for(let m of match(r.filter(x=>x!==b)))o.push([[a,b],...m]);return o;}
  const M=match([0,1,2,3,4,5]);
  const U=mask(A);
  const cases=[
    {id:0,L:[[0,729],[1,733],[8,823],[7,851],[5,1063],[3,1053],[9,1246]],Y:[316,353,449,998,1328,1367,1437],p:1430,expected:[20,119,2097]},
    {id:2,L:[[0,729],[1,733],[8,823],[7,849],[5,1063],[3,1053],[10,1083]],Y:[131,395,456,765,884,1158,1447],p:1301,expected:[21,109,1715]}
  ];
  function assert(x,msg){if(!x)throw Error(msg);}
  for(const {id,L,Y,p,expected} of cases){
    const Ls=L.map(x=>x[1]), Lm=mask(Ls), H=new Map();
    for(const [m,l] of L)for(const [i,j] of M[m]){
      const k=A[i]+","+A[j],h=mask(plane(A[i],A[j],l));
      if(H.has(k))assert(H.get(k)===h,"inconsistent fixed host");H.set(k,h);
    }
    const hs=[...H.values()];let F=mask([...A,...Ls,...Y]),hu=0n;
    for(const h of hs)hu|=h;
    for(const [h,k] of pairs(hs)){let q=h&k;assert(q===0n||one(q),"fixed intersection");F|=q;}
    const fs=pts.filter(x=>has(F,x));assert(cap([...fs,p]),"base cap");
    let p0=0n,E=0n;const O=Array.from({length:2187},()=>[]);
    for(const x of fs){p0|=sm(p,x);for(const a of A)if(a!==x)for(const q of sec(a,x)){E|=bits[q];O[q].push([a,x]);}}
    assert(!intersects(E,F)&&!intersects(p0,F|E|hu),"base owners");
    const C=[], PA=new Map(), EA=new Map();
    for(const t of pts){
      if(has(F|bits[p]|p0|E,t)||!cap([...fs,p,t]))continue;
      if(hs.some(h=>has(h,t)&&fs.filter(x=>has(h,x)).length===4))continue;
      const pt=sm(p,t);if(intersects(pt,F|E|hu))continue;
      let ok=true;let ta=[];
      for(const a of A){
        let z=sm(a,t);ta.push(z);
        if(intersects(z,F|bits[p]|p0|pt)){ok=false;break;}
        for(const q of sec(a,t)){
          if(hs.some(h=>has(h,q)&&!subset(bits[a]|bits[t],h))){ok=false;break;}
          for(const [b,x] of O[q]){
            if(a===b){ok=false;break;}
            const key=[a,b].sort((a,b)=>a-b).join(",");
            if(H.has(key)&&!subset(bits[t]|bits[x],H.get(key))){ok=false;break;}
          }
          if(!ok)break;
        }
        if(!ok)break;
      }
      if(ok){C.push(t);PA.set(t,pt);EA.set(t,ta);}
    }
    const cm=mask(C),S=F|cm,ss=pts.filter(x=>has(S,x)),nonA=ss.filter(x=>!has(U,x));
    const rosters=[], groups=new Map();
    for(const [a,b] of pairs(A))groups.set(a+","+b,[]);
    for(const a of A)for(const x of nonA)groups.set(a+","+x,[]);
    const visited=new Set();
    function addRosterPlane(h,us,represented){
      const hm=mask(h),um=mask(us);let key=hm.toString();
      if(visited.has(key))return;visited.add(key);
      if(h.length!==13||(hm&U)!==um||intersects(hm,bits[p]|p0)||(!represented&&intersects(hm,Lm)))return;
      let compulsory=hm&F;
      for(const z of hs){
        if(represented&&z===hm)continue;
        const q=z&hm;if(q!==0n&&!one(q))return;compulsory|=q;
      }
      for(const q of h)for(const [a,x] of O[q])compulsory|=bits[a]|bits[x];
      if(!subset(compulsory,hm&S))return;
      // Enumerate every four-short roster directly by the number of A.
      for(const tail of choose(h.filter(x=>has(S&~U,x)),4-us.length)){
        const rr=[...us,...tail],rm=mask(rr);
        if(!subset(compulsory,rm)||!cap(uniq([...fs,p,...rr])))continue;
        const all=uniq([...fs,p,...rr]);let lineEnds=0n;for(const [x,y] of pairs(all))lineEnds|=sm(x,y);
        let fb=0n;
        for(const t of C){
          let bad=has((hm&~rm)|lineEnds,t)||intersects(PA.get(t),hm);
          if(!bad)for(let k=0;k<6;k++)if(intersects(EA.get(t)[k],hm)&&!subset(bits[A[k]]|bits[t],rm)){bad=true;break;}
          if(bad)fb|=bits[t];
        }
        let req=rm&cm;if(intersects(req,fb))continue;
        let g=[];if(us.length===2)g.push(us.join(","));
        for(const a of us)for(const x of tail)g.push(a+","+x);
        let i=rosters.length;rosters.push({hm,rm,req,fb,g});
        for(const k of g)groups.get(k).push(i);
      }
    }
    // Fixed labels are enumerated before the missing and single labels.
    for(const [a,b] of pairs(A)){
      let k=a+","+b;
      if(H.has(k))addRosterPlane(pts.filter(x=>has(H.get(k),x)),[a,b],true);
    }
    for(const [a,b] of pairs(A))if(!H.has(a+","+b))for(const x of nonA)addRosterPlane(plane(a,b,x),[a,b],false);
    for(const a of A){
      let exclude=Lm;for(const h of hs)if(has(h,a))exclude|=h;
      for(const [x,y] of pairs(nonA.filter(x=>!has(exclude,x))))addRosterPlane(plane(a,x,y),[a],false);
    }
    assert(JSON.stringify([fs.length,C.length,rosters.length])===JSON.stringify(expected),"domain count "+[fs.length,C.length,rosters.length]);
    const n=rosters.length,rb=Array.from({length:n},(_,i)=>1n<<BigInt(i)),allR=(1n<<BigInt(n))-1n;
    const compat=Array(n).fill(0n);
    // Direct pairwise intersection test; deliberately not the inverse-index method.
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const r=rosters[i],s=rosters[j],q=r.hm&s.hm;
      if(intersects(r.req,s.fb)||intersects(s.req,r.fb))continue;
      if(q!==0n&&(!one(q)||!subset(q,r.rm&s.rm)))continue;
      compat[i]|=rb[j];compat[j]|=rb[i];
    }
    const rs=Array.from({length:2187},()=>0n),bs=Array.from({length:2187},()=>0n);
    for(let i=0;i<n;i++)for(const t of C){if(has(rosters[i].req,t))rs[t]|=rb[i];if(has(rosters[i].fb,t))bs[t]|=rb[i];}
    const need=37-fs.length;
    const gl=[...groups.entries()].map(([k,rr])=>({k,rr,x:Number(k.split(",")[1])}));
    const gi=new Map(gl.map((g,i)=>[g.k,i]));
    const doneBit=gl.map((_,i)=>1n<<BigInt(i));
    const covers=rosters.map(r=>r.g.reduce((b,k)=>b|doneBit[gi.get(k)],0n));
    let nodes=0,units=0,rounds=0;
    function search(B,allow,live,done){
      if(++nodes>100000)throw Error("deferred");
      for(;;){
        rounds++;
        let ob=B,oa=allow,ol=live,od=done;
        const b=C.filter(t=>has(B,t));let av=C.filter(t=>has(allow,t));
        if(!subset(B,allow)||b.length>need||av.length<need||!cap([...fs,p,...b]))return false;
        if(b.length===need)allow=B;if(av.length===need)B=allow;
        // Candidate incompatibility: selected A-secants may not meet other selected anchor secants.
        for(const t of b)for(const u of av)if(t!==u){
          if(intersects(sm(t,u),F|bits[p])||EA.get(t).some(z=>intersects(z,PA.get(u)))||EA.get(u).some(z=>intersects(z,PA.get(t))))allow&=~bits[u];
        }
        if(!subset(B,allow))return false;
        for(const t of C){if(!has(allow,t))live&=~rs[t];if(has(B,t))live&=~bs[t];}
        let best=null;
        for(let g=0;g<gl.length;g++){
          if((done&doneBit[g])!==0n)continue;
          const {x,rr}=gl[g],choices=rr.filter(i=>(live&rb[i])!==0n);
          if(!has(F|B,x)){if(!choices.length)allow&=~bits[x];continue;}
          if(!choices.length)return false;
          if(choices.length===1){
            const i=choices[0],r=rosters[i];B|=r.req;allow&=~r.fb;live&=compat[i];done|=covers[i];units++;
          }else{
            let rqs=cm,fbs=cm,support=0n;
            for(const i of choices){rqs&=rosters[i].req;fbs&=rosters[i].fb;support|=compat[i]|rb[i];}
            B|=rqs;allow&=~fbs;live&=support;
            if(best===null||choices.length<best.length)best=choices;
          }
        }
        if(ob===B&&oa===allow&&ol===live&&od===done){
          if(best!==null){for(const i of best){const r=rosters[i];if(search(B|r.req,allow&~r.fb,live&compat[i],done|covers[i]))return true;}return false;}
          if(C.filter(t=>has(B,t)).length===need)return true;
          const t=C.find(t=>has(allow&~B,t));assert(t!==undefined,"branch");
          return search(B|bits[t],allow,live,done)||search(B,allow&~bits[t],live,done);
        }
      }
    }
    let result=search(0n,cm,allR,0n);
    log({id,known:fs.length,candidates:C.length,rosters:n,groups:gl.length,result,nodes,units,rounds});
    assert(!result,"necessary completion survives");
  }
})(x=>console.log(JSON.stringify(x)));
