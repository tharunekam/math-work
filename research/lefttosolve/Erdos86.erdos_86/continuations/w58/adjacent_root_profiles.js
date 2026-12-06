'use strict';

// A retained root edge is axis zero. Transverse labels are numbered 0..n-2.
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
const choose2=k=>k*(k-1)/2;
const key=a=>a.join(',');
function assert(ok,message){if(!ok)throw Error(message);}
function labels(mask,m){return Array.from({length:m},(_,i)=>i).filter(i=>mask&(1<<i));}
function profiles(P,n,m){
  const axes=labels(P,m),out=[];
  function visit(arr,k){
    if(k===axes.length){out.push(arr.slice());return;}
    for(let v=1;v<=n;v++){arr[axes[k]]=v;visit(arr,k+1);}
  }
  visit(Array(m).fill(0),0);return out;
}
function hall(P,Q,a,n){
  for(let S=P;;S=(S-1)&P){
    let cap=0;for(const i of labels(S,n-1))cap+=n-a[i]-Number(!!(Q&(1<<i)));
    if(cap<choose2(pop(S)))return false;
    if(S===0)break;
  }
  return true;
}
function rank(c){
  const ordered=c.slice().sort((a,b)=>a-b),p=c.length;
  let rho=p,total=0;
  for(let k=1;k<=p;k++){
    total+=ordered[k-1];
    if(total<choose2(k))return -1;
    rho=Math.min(rho,p-k+total-choose2(k));
  }
  return rho;
}
function oneRoot(values,n){
  const c=values.map(v=>n-v).sort((a,b)=>a-b);let acc=0;
  return c.every((v,k)=>(acc+=v)>=choose2(k+1));
}
function cube(n){
  const N=1<<n,m=n-1,ids=Array.from({length:N},()=>Array(n)),edges=[],faces=[],pairs=[];
  for(let d=0;d<n;d++)for(let x=0;x<N;x++)if(!(x&(1<<d))){
    const y=x^(1<<d);ids[x][d]=ids[y][d]=edges.length;edges.push([x,y]);
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j))))faces.push([
      ids[x][i],ids[x][j],ids[x^(1<<i)][j],ids[x^(1<<j)][i]]);
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)pairs.push([i,j]);
  return{N,m,n,ids,edges,faces,pairs};
}
function layer(c,P,T){
  const {n,m,pairs}=c,out=new Map();let valid=0;
  for(let mask=0;mask<1<<(2*pairs.length);mask++){
    const a=Array(m).fill(0);
    for(const i of labels(P,m))a[i]=1+Number(!!(T&(1<<i)));
    let good=true;
    for(let k=0;k<pairs.length;k++){
      const [i,j]=pairs[k],v=(mask>>(2*k))&3;
      if((P&(1<<i))&&(P&(1<<j))&&v===3){good=false;break;}
      if(a[i]&&(v&1))a[i]++;
      if(a[j]&&(v&2))a[j]++;
    }
    if(good){valid++;if(!out.has(key(a)))out.set(key(a),{a,mask});}
  }
  return{out,valid};
}
function validate(c,P,Q,T,lower,upper){
  const {n,m,ids,edges,faces,pairs}=c,selected=new Set([ids[0][0]]);
  for(let i=0;i<m;i++)if(T&(1<<i))selected.add(ids[1<<(i+1)][0]);
  for(const [side,R,example] of [[0,P,lower],[1,Q,upper]]){
    for(const i of labels(R,m))selected.add(ids[side][i+1]);
    for(let k=0;k<pairs.length;k++){
      const [i,j]=pairs[k],v=(example.mask>>(2*k))&3;
      if(v&1)selected.add(ids[side^(1<<(i+1))][j+1]);
      if(v&2)selected.add(ids[side^(1<<(j+1))][i+1]);
    }
  }
  assert(faces.every(f=>f.some(e=>!selected.has(e))),'actual cube has full face');
  for(const [side,R,example] of [[0,P,lower],[1,Q,upper]]){
    const d=v=>ids[v].filter(e=>selected.has(e)).length;
    assert(d(side)===pop(R)+1,'root degree');
    for(const i of labels(R,m))assert(d(side^(1<<(i+1)))===example.a[i],'requested degree');
  }
}
const census={};
for(let n=2;n<=4;n++){
  const c=cube(n),{m}=c,types=new Map(),seen=new Map();
  const cnt={normalizedSquareFree:0,labelledTargets:0,realizable:0,
    unlabelledMultisetPairs:0,attainableIntersectionChecks:0,
    independentPassJointFail:0};
  const masks=1<<m,cache=new Map();
  for(let P=0;P<masks;P++)for(let T=0;T<masks;T++)cache.set(P*masks+T,layer(c,P,T));
  for(let P=0;P<masks;P++)for(let Q=0;Q<masks;Q++){
    const actual=new Map();
    for(let T=0;T<masks;T++)if(!(P&Q&T)){
      const l=cache.get(P*masks+T),u=cache.get(Q*masks+T);
      cnt.normalizedSquareFree+=l.valid*u.valid;
      for(const [ka,a]of l.out)for(const [kb,b]of u.out){
        const idx=ka+'|'+kb;
        if(!actual.has(idx))actual.set(idx,[T,a,b]);
      }
    }
    const p=pop(P),q=pop(Q);
    for(const a of profiles(P,n,m))for(const b of profiles(Q,n,m)){
      cnt.labelledTargets++;
      const expect=hall(P,Q,a,n)&&hall(Q,P,b,n);
      const witness=actual.get(key(a)+'|'+key(b));assert(expect===!!witness,'labelled criterion');
      const aa=a.filter(Boolean).sort((x,y)=>x-y),bb=b.filter(Boolean).sort((x,y)=>x-y);
      const unkey=key(aa)+'|'+key(bb);
      if(!types.has(unkey))types.set(unkey,[aa,bb]);
      if(!seen.has(unkey))seen.set(unkey,new Set());
      const separate=oneRoot([q+1,...aa],n)&&oneRoot([p+1,...bb],n);
      if(separate&&!expect)cnt.independentPassJointFail++;
      if(expect){
        cnt.realizable++;validate(c,P,Q,...witness);seen.get(unkey).add(pop(P&Q));
      }
    }
  }
  for(const [k,[a,b]]of types){
    const p=a.length,q=b.length,r0=Math.max(0,p+q-m);
    const r1=Math.min(rank(a.map(v=>n-v)),rank(b.map(v=>n-v)));
    for(let r=0;r<=Math.min(p,q);r++){
      cnt.attainableIntersectionChecks++;
      assert(seen.get(k).has(r)===(r0<=r&&r<=r1),'overlap-rank interval');
    }
    assert((seen.get(k).size>0)===(oneRoot([1+q,...a],n)&&oneRoot([1+p,...b],n)),
      'unlabelled independent criterion');
  }
  cnt.unlabelledMultisetPairs=types.size;census['Q'+n]=cnt;
}
// Build a graph attaining the universal uniform degree bound on the whole closed
// host neighborhood of the distinguished edge, including unretained neighbors.
function uniformNeighborhood(n){
  const c=cube(n),{m,ids,faces}=c,D=Math.floor((2*n+1)/3),p=D-1;
  const lower=(1<<p)-1,upper=lower<<(m-p),overlap=lower&upper;
  const retained=new Set([ids[0][0]]);
  for(let i=0;i<m;i++)if(!(overlap&(1<<i)))retained.add(ids[1<<(i+1)][0]);
  for(const [side,R] of [[0,lower],[1,upper]]){
    const avail=Array.from({length:m},(_,i)=>(R&(1<<i))?
      Array(n-D-Number(!!(overlap&(1<<i)))).fill(-1):[]);
    const requests=c.pairs.filter(([i,j])=>(R&(1<<i))&&(R&(1<<j)));
    function place(k,used){
      for(const i of requests[k])for(let h=0;h<avail[i].length;h++){
        const token=i*n+h;
        if(used.has(token))continue;
        used.add(token);const displaced=avail[i][h];
        if(displaced<0||place(displaced,used)){avail[i][h]=k;return true;}
      }
      return false;
    }
    for(let k=0;k<requests.length;k++)assert(place(k,new Set()),'uniform neighborhood matching');
    for(let i=0;i<m;i++){
      const v=side^(1<<(i+1));
      if(R&(1<<i))retained.add(ids[side][i+1]);
      const banned=new Set(avail[i].filter(k=>k>=0).map(k=>requests[k].find(j=>j!==i)));
      let remain=D-Number(!!(R&(1<<i)))-Number(!(overlap&(1<<i)));
      for(let j=0;j<m&&remain;j++)if(i!==j&&!banned.has(j)){retained.add(ids[v][j+1]);remain--;}
      assert(remain===0,'uniform neighborhood outgoing total');
    }
  }
  assert(faces.every(face=>face.some(e=>!retained.has(e))),'uniform neighborhood square');
  const sites=new Set([0,1]);
  for(let i=0;i<m;i++)for(const side of [0,1])sites.add(side^(1<<(i+1)));
  for(const v of sites)assert(ids[v].filter(e=>retained.has(e)).length===D,'closed host neighborhood');
  return{n,D,checkedSites:sites.size,checkedFaces:faces.length};
}
const uniformChecks=Array.from({length:12},(_,k)=>uniformNeighborhood(k+1));
process.stdout.write(JSON.stringify({scope:'two adjacent retained roots with all retained-neighbor degrees prescribed',
  census,minimalLabelledObstruction:{n:3,P:[0],Q:[0],lower:[3],upper:[1]},
  uniformChecks,kernelChecked:false},null,2)+'\n');
