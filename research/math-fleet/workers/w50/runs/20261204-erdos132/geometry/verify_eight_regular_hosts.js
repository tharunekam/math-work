"use strict";

function recoverEightOnHost(input,target) {
  const {n,degree,exp}=input,p=BigInt(input.p),k=BigInt(input.k),w=BigInt(input.w),g=BigInt(input.g);
  const mod=x=>(x%p+p)%p;
  function power(a,j){let r=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)r=r*a%p;return r}
  const F=1n<<BigInt(exp);
  if(p!==k*F+1n||k%2n!==1n||k>=F||power(w,(p-1n)/2n)!==p-1n||p<=256n**BigInt(degree))throw Error("Proth or norm bound");
  const H=Array.from({length:n},(_,i)=>power(g,BigInt(i)));
  if(new Set(H).size!==n||power(g,BigInt(n))!==1n)throw Error("bad root");
  const host=H.map((a,i)=>[a,H[(n-i)%n]]),dist=(a,b)=>mod((a[0]-b[0])*(a[1]-b[1]));
  const steps=input.steps??Array.from({length:n>>1},(_,i)=>i+1);
  const old=steps.map(i=>dist(host[0],host[i])),oldSet=new Set(old);
  if(oldSet.size!==old.length||oldSet.has(0n))throw Error("chord residues");
  const pointKey=(a,b)=>a+","+b;
  const candidates=new Map();
  const add=(x,y)=>candidates.set(pointKey(x,y),[x,y]);
  for(const [x,y] of host)add(x,y);add(0n,0n);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const [za,wa]=host[a],[zb,wb]=host[b],[zc,wc]=host[c];
    const T=wb-wa,U=zb-za,V=wc-wa,W=zc-za,det=mod(T*W-U*V);
    if(!det)throw Error("collinear reduction");
    const den=power(det,p-2n);
    for(const va of old)for(const vb of old)for(const vc of old){
      const s=va-vb,t=va-vc,x=mod((s*W-t*U)*den),y=mod((T*t-V*s)*den);
      if(dist([x,y],host[a])===va)add(x,y);
    }
  }
  const points=[...candidates.values()],index=new Map(points.map((v,i)=>[pointKey(...v),i]));
  const hostIndices=host.map(v=>index.get(pointKey(...v))),center=index.get("0,0");
  const regular=new Set([...hostIndices,center]);
  const pair=points.map(a=>points.map(b=>dist(a,b)));
  const union=(a,b)=>[...new Set([...a,...b])];
  let orbits=0,max=0,nodes=0,maxPool=0,witnesses=[];
  for(let S=0;S<1<<n;S++){
    const pins=hostIndices.filter((_,i)=>S>>i&1);if(pins.length!==8)continue;
    let canon=true;for(const sign of [1,-1])for(let q=0;q<n&&canon;q++){let z=0;for(let j=0;j<n;j++)if(S>>j&1)z|=1<<((q+sign*j+n)%n);if(z<S)canon=false}
    if(!canon)continue;
    if(input.steps&&pins.some(i=>pins.some(j=>i!==j&&!oldSet.has(pair[i][j]))))continue;
    orbits++;
    const B=new Set(pins),pal=points.map((_,i)=>union(old,pins.map(j=>pair[i][j])));
    const free=points.map((_,i)=>i).filter(i=>!B.has(i)&&pal[i].length<=8);
    maxPool=Math.max(maxPool,free.length);
    function visit(picked,remaining,colors,off){
      nodes++;if(off&&8+picked.length>max)max=8+picked.length;
      if(picked.length===target){if(off)witnesses.push([S,picked]);return}
      for(let j=0;j<remaining.length;j++){
        const x=remaining[j],vals=union(union(colors,pal[x]),picked.map(y=>pair[x][y]));
        if(vals.length>8)continue;
        const tail=remaining.slice(j+1).filter(y=>union(union(vals,pal[y]),[pair[x][y]]).length<=8);
        visit([...picked,x],tail,vals,off||!regular.has(x));
      }
    }
    visit([],free,old,false);
  }
  return {n,orbits,numberOfCandidates:points.length,maxPool,nodes,maximumWithNonhost:max,witnesses};
}

function eightPairedAxes(input,target) {
  const order=input.n,n=order/2,{exp,degree}=input,p=BigInt(input.p),k=BigInt(input.k),w=BigInt(input.w),g=BigInt(input.g);
  const mod=x=>(x%p+p)%p;
  function power(a,j){let r=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)r=r*a%p;return r}
  const F=1n<<BigInt(exp);
  if(p!==k*F+1n||k%2n!==1n||k>=F||power(w,(p-1n)/2n)!==p-1n||p<=4096n**BigInt(degree))throw Error("Proth or norm bound");
  const U=Array.from({length:order},(_,i)=>power(g,BigInt(i)));
  if(new Set(U).size!==order||power(g,BigInt(order))!==1n)throw Error("root order");
  const pack=(a,b)=>mod(a)+p*mod(b);
  const plus=(x,y)=>pack(x%p+y%p,x/p+y/p),minus=(x,y)=>pack(x%p-y%p,x/p-y/p);
  const mul=(x,y)=>pack(x%p*(y%p)+w*(x/p)*(y/p),(x%p)*(y/p)+(x/p)*(y%p));
  const dist=(a,b)=>mul(minus(a[0],b[0]),minus(a[1],b[1]));
  function squareRoot(delta){
    if(delta===0n)return 0n;
    let v=delta,extension=false;
    if(power(v,(p-1n)/2n)!==1n){v=mod(v*power(w,p-2n));extension=true}
    let r=power(v,(k+1n)/2n),t=power(v,k),c=power(w,k),m=exp;
    while(t!==1n){let i=1,s=t*t%p;while(s!==1n&&i<m){s=s*s%p;i++}
      if(i>=m)throw Error("square root failure");
      const b=power(c,1n<<BigInt(m-i-1));r=r*b%p;t=t*b%p*b%p;c=b*b%p;m=i;}
    const root=extension?pack(0n,r):r;if(mul(root,root)!==delta)throw Error("bad root");return root;
  }
  if(input.octagonFree){
    if(n!==8)throw Error("regular octagon only");
    const old=Array.from({length:4},(_,i)=>mod(2n-U[2*i+2]-U[(order-2*i-2)%order]));
    const all=new Set([2n*power(3n,p-2n)%p]);
    for(const a of old)for(const b of old)all.add(a*power(b,p-2n)%p);
    const kept=[];
    for(const u of all)for(const t of [squareRoot(u),minus(0n,squareRoot(u))]){
      const fresh=Array.from({length:4},(_,i)=>{const T=mod(U[2*i+1]+U[order-2*i-1]);return minus(plus(1n,u),mul(t,T))});
      if(fresh.some(x=>old.includes(x))||new Set(fresh).size!==4)continue;
      const palette=new Set([...old,...fresh]);
      if(old.every(x=>palette.has(mul(x,u))))kept.push([String(u),String(t)]);
    }
    return {scales:all.size,kept}
  }
  const host=Array.from({length:n},(_,i)=>[U[2*i],U[(order-2*i)%order]]);
  const old=Array.from({length:n>>1},(_,i)=>dist(host[0],host[i+1]));
  const pointKey=(x,y)=>x+","+y,candidates=new Map();
  const add=(x,y)=>candidates.set(pointKey(x,y),[x,y]);for(const [x,y] of host)add(x,y);add(0n,0n);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const [za,wa]=host[a],[zb,wb]=host[b],[zc,wc]=host[c],T=wb-wa,U=zb-za,V=wc-wa,W=zc-za,det=mod(T*W-U*V);
    if(!det)throw Error("collinear pins");const inv=power(det,p-2n);
    for(const va of old)for(const vb of old)for(const vc of old){
      const x=mod(((va-vb)*W-(va-vc)*U)*inv),y=mod((T*(va-vc)-V*(va-vb))*inv);
      if(dist([x,y],host[a])===va)add(x,y);
    }
  }
  const cramerSize=candidates.size;
  for(let j=0;j<n;j++)for(let i=0;i<n;i++)for(const v of old){
    const a=(2*i-j+order)%order,T=mod(U[a]+U[(order-a)%order]);
    const r=squareRoot(mod(T*T-4n*(1n-v)));
    for(const a of [r,minus(0n,r)]){
      const t=mul(plus(T,a),(p+1n)/2n);
      if(plus(minus(mul(t,t),mul(T,t)),mod(1n-v))!==0n)throw Error("bad quadratic");
      add(mul(t,U[j]),mul(t,U[(order-j)%order]));
    }
  }
  const points=[...candidates.values()],index=new Map(points.map((v,i)=>[pointKey(...v),i]));
  const hostIndices=host.map(v=>index.get(pointKey(...v))),center=index.get("0,0");
  const regular=new Set([...hostIndices,center]);
  const pair=points.map(a=>points.map(b=>dist(a,b)));
  const union=(a,b)=>[...new Set([...a,...b])];
  let orbits=0,max=0,nodes=0,maxPool=0,witnesses=[];
  for(let S=0;S<1<<n;S++){
    const pins=hostIndices.filter((_,i)=>S>>i&1);if(pins.length!==8)continue;
    let canon=true;for(const sign of [1,-1])for(let q=0;q<n&&canon;q++){let z=0;for(let j=0;j<n;j++)if(S>>j&1)z|=1<<((q+sign*j+n)%n);if(z<S)canon=false}
    if(!canon)continue;orbits++;
    const B=new Set(pins),pal=points.map((_,i)=>union(old,pins.map(j=>pair[i][j])));
    const free=points.map((_,i)=>i).filter(i=>!B.has(i)&&pal[i].length<=8);
    maxPool=Math.max(maxPool,free.length);
    function visit(picked,remaining,colors,off){
      nodes++;if(off&&8+picked.length>max)max=8+picked.length;
      if(picked.length===target){if(off)witnesses.push([S,picked]);return}
      for(let j=0;j<remaining.length;j++){
        const x=remaining[j],vals=union(union(colors,pal[x]),picked.map(y=>pair[x][y]));
        if(vals.length>8)continue;
        const tail=remaining.slice(j+1).filter(y=>union(union(vals,pal[y]),[pair[x][y]]).length<=8);
        visit([...picked,x],tail,vals,off||!regular.has(x));
      }
    }
    visit([],free,old,false);
  }
  return {n,orbits,cramerSize,numberOfCandidates:points.length,maxPool,nodes,maximumWithNonhost:max,witnesses};
}

function eightRegularHost(n,p,g,from,to,target,exactlyEightOnCircle=false) {
  const pow=(x,k)=>{let a=1;for(;k;k=Math.floor(k/2),x=x*x%p)if(k%2)a=a*x%p;return a};
  if(pow(g,n)!==1)throw Error("root order wrong");
  const H=Array.from({length:n},(_,i)=>pow(g,i));
  if(new Set(H).size!==n)throw Error("not primitive");
  const mod=x=>(x%p+p)%p;
  const make=(a,b)=>a*p+b, A=x=>Math.floor(x/p),B=x=>x%p;
  const dist=(x,y)=>mod((A(x)-A(y))*(B(x)-B(y)));
  const host=H.map((x,i)=>make(x,H[(n-i)%n])),good=new Set([0,...host]);
  const full=Array.from({length:n>>1},(_,i)=>dist(host[0],host[i+1]));
  if(new Set(full).size!==full.length||full.includes(0))throw Error("bad host field");
  const radii=host.map(x=>Uint16Array.from({length:p*p},(_,z)=>dist(x,z)));
  const masks=[];
  for(let mask=0;mask<1<<n;mask++){
    let pop=0;for(let d=mask;d;d&=d-1)pop++;if(pop!==8)continue;
    let canon=true;for(let dir of [1,-1])for(let k=0;k<n&&canon;k++){let v=0;for(let j=0;j<n;j++)if(mask>>j&1)v|=1<<((k+dir*j+n)%n);if(v<mask)canon=false}
    if(canon)masks.push(mask);
  }
  const stats={all:masks.length,examined:0,excluded:0,weak:0,witnesses:[],maxCandidates:0};
  for(let q=from;q<Math.min(to,masks.length);q++){
    const mask=masks[q],pins=host.map((_,i)=>i).filter(i=>mask>>i&1),old=new Set();
    for(let i=0;i<8;i++)for(let j=0;j<i;j++)old.add(dist(host[pins[i]],host[pins[j]]));
    if(old.size<7||old.size>8){stats.weak++;continue}stats.examined++;
    const oldBits=Array.from({length:p},(_,i)=>old.has(i)),baseSet=new Set(pins.map(i=>host[i])),base=[],groups=new Map();
    for(let z=0;z<p*p;z++)if(!baseSet.has(z)&&(!exactlyEightOnCircle||!good.has(z)||z===0)){let fresh=-1,ok=true,oldhits=0;for(const i of pins){let v=radii[i][z];if(oldBits[v]){oldhits++;continue}if(old.size===8||fresh!==-1&&v!==fresh){ok=false;break}fresh=v}
      if(!ok)continue;
      if(z!==0&&oldhits<2*old.size-8)continue;
      if(fresh===-1)base.push(z);else{if(!groups.has(fresh))groups.set(fresh,[]);groups.get(fresh).push(z)}
    }
    let witness=null;
    const palettes=old.size===8?[-1]:Array.from({length:p},(_,i)=>i);
    for(const r of palettes){const cand=[...base,...(groups.get(r)||[])];
      stats.maxCandidates=Math.max(stats.maxCandidates,cand.length);if(cand.length<target)continue;
      const compatible=(x,y)=>{const d=dist(x,y);return oldBits[d]||d===r};
      function visit(left,picked,off){
        if(picked.length===target){if(off)witness={mask,palette:r,picked};return}
        for(let i=0;i<left.length&&!witness;i++){if(left.length-i+picked.length<target)break;
          const x=left[i],more=left.slice(i+1).filter(y=>compatible(x,y));visit(more,[...picked,x],off||!good.has(x))}
      }
      visit(cand,[],false);if(witness)break;
    }
    if(witness)stats.witnesses.push(witness);else stats.excluded++;
  }
  return stats;
}
module.exports={eightRegularHost};
if(require.main===module){
const axisInputs=[
  {
    "n": 16,
    "degree": 8,
    "p": "20757778578737256449508514988033",
    "k": "131",
    "exp": 97,
    "w": "3",
    "g": "4941558748216319771680404655844"
  },
  {
    "n": 18,
    "degree": 6,
    "p": "1445044143758111435390977",
    "k": "153",
    "exp": 73,
    "w": "5",
    "g": "61705071292003549733924"
  },
  {
    "n": 20,
    "degree": 8,
    "p": "49913742383986532683932688711681",
    "k": "315",
    "exp": 97,
    "w": "11",
    "g": "27826562785754574430783881152719"
  },
  {
    "n": 22,
    "degree": 10,
    "p": "7398483024538841748582590097520397910017",
    "k": "2783",
    "exp": 121,
    "w": "3",
    "g": "6218977970791870959135825815358022535701"
  }
];
for(const a of axisInputs){const r=eightPairedAxes(a,9);if(r.witnesses.length||r.maximumWithNonhost>12)throw Error("possible calibrated extension");console.log("calibrated",JSON.stringify(r));}
const free=eightPairedAxes({...axisInputs[0],octagonFree:true},9);
if(free.kept.length!==2||free.kept.some(row=>row[0]!=="1"))throw Error("unhandled octagon scale");
console.log("free octagon scales",JSON.stringify(free));
const cramerInputs=[
  {
    "n": 12,
    "degree": 4,
    "p": "77309411329",
    "k": "9",
    "exp": 33,
    "w": "7",
    "g": "29913154441"
  },
  {
    "n": 13,
    "degree": 12,
    "p": "129775730198364984978224990650369",
    "k": "819",
    "exp": 97,
    "w": "17",
    "g": "47878992729998943386945468636366"
  },
  {
    "n": 16,
    "degree": 8,
    "p": "332041393326771929089",
    "k": "9",
    "exp": 65,
    "w": "19",
    "g": "162002344901108283284",
    "steps": [
      1,
      3,
      4,
      5,
      7,
      8
    ]
  }
];
for(const a of cramerInputs){const r=recoverEightOnHost(a,9);if(r.witnesses.length||r.maximumWithNonhost>12)throw Error("possible Cramer extension");console.log("three old pins",JSON.stringify(r));}
for(const [n,p,g] of [[14,113,4],[15,31,9],[16,97,70],[17,103,9],[18,37,4]]){const r=eightRegularHost(n,p,g,0,2000,9);if(r.witnesses.length)throw Error("small-prime extension");console.log("seven or eight old chords",n,JSON.stringify(r));}

}
