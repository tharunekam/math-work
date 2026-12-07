// Exact pentagon inequality, rational margins and original triangles/edge energies.
function replay(){
  const check=(v,msg)=>{if(!v)throw Error(msg);};
  const sum=a=>a.reduce((u,v)=>u+v,0);
  const g=(a,b)=>b===0n?a:g(b,a%b);
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=g(a<0n?-a:a,b);return [a/d,b/d];}
  const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
  const sub=(a,b)=>add(a,[-b[0],b[1]]);
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const div=(a,b)=>mul(a,[b[1],b[0]]);
  const b=Q(99,10000000), xi=Q(1,1000000), theta=add(b,xi), bad=mul(Q(200),xi);
  const d=Q(1,12500), margin=Q(1,4000000);
  const square=x=>mul(x,x), one=Q(1);
  check(lt(mul(Q(99,5),theta),square(sub(Q(3,200),bad))),'outside degree');
  check(lt(add(mul(Q(20),theta),bad),Q(1,1000)),'new class size');
  const low=Q(199,1000),high=Q(201,1000);
  check(le(Q(12,25),div(sub(sub(Q(1,2),d),mul(Q(2),high)),high)),'selector lower');
  check(le(div(sub(add(Q(1,2),d),mul(Q(2),low)),low),Q(13,25)),'selector upper');
  check(lt(div(add(Q(4),mul(Q(2),square(Q(13,25)))),Q(10)),Q(23,50)),'outside coefficient');
  check(lt(Q(1,40),sub(Q(12,125),mul(Q(23,50),Q(30,199)))),'missing cost margin');
  check(lt(mul(div(Q(12),low),add(one,Q(1200,199))),Q(425)),'class stability');
  check(lt(margin,sub(sub(mul(b,square(sub(one,mul(Q(2),d)))),mul(Q(3,25),d)),mul(Q(2,25),square(d)))),'left transport');
  check(lt(margin,sub(sub(mul(b,sub(one,mul(Q(11),d))),mul(Q(3,25),d)),mul(Q(1,2),square(d)))),'right transport');
  const result={pentagonVectors:0,positiveEqualityVectors:0,physicalGraphs:0,physicalSelectors:0,physicalHalfOrLocalMinima:0,positiveOutsideCases:0,changedPhysicalVertices:0};
  for(let id=0;id<12**5;id++){
    let h=id;const z=Array.from({length:5},()=>{const x=h%12;h=Math.floor(h/12);return x;});
    const r=sum(z)-Math.max(...z.map((x,i)=>x+z[(i+2)%5]));
    const e=sum(z.map((x,i)=>x*z[(i+1)%5]));
    check(5*r*r<=9*e,'weighted vertex cover');
    if(e>0&&5*r*r===9*e){check(z.every(x=>x===z[0]),'positive equality');result.positiveEqualityVectors++;}
    result.pentagonVectors++;
  }
  const ok=(u,v)=>[1,4].includes((u-v+5)%5);
  const mass=1000000000;
  for(let turn=0;turn<20;turn++){
    const t=1+turn, w=Array(10).fill(mass/10);
    w[0]-=2*t;w.push(t,t);
    const old=Array.from({length:10},(_,i)=>Math.floor(i/2));old.push(2,4);
    const edges=[],has=Array.from({length:12},()=>Array(12).fill(false));
    function link(u,v){edges.push([u,v]);has[u][v]=has[v][u]=true;}
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(ok(old[i],old[j]))link(i,j);
    for(const j of [8,9,2])link(10,j);
    for(const j of [6,7,3])link(11,j);
    link(10,11);
    check(!edges.some(([u,v])=>has[u].some((x,j)=>x&&has[v][j])),'original graph triangles');
    const product=(i,j)=>BigInt(w[i])*BigInt(w[j]);
    const neighbours=old.map((_,i)=>Array.from({length:5},(_,j)=>sum(w.filter((_,k)=>has[i][k]&&old[k]===j))));
    const labels=old.map((label,i)=>{
      const a=neighbours[i];if(sum(a.filter((_,j)=>!ok(label,j)))<=mass/100)return label;
      const kept=a.map((_,j)=>a[(j+1)%5]+a[(j+4)%5]);
      result.changedPhysicalVertices++;return kept.indexOf(Math.max(...kept));
    });
    let extra=0n,missing=0n,oldExtra=0n;
    for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){
      if(has[i][j]&&!ok(old[i],old[j]))oldExtra+=product(i,j);
      if(has[i][j]&&!ok(labels[i],labels[j]))extra+=product(i,j);
      if(!has[i][j]&&ok(labels[i],labels[j]))missing+=product(i,j);
    }
    const mass2=BigInt(mass)**2n;check(oldExtra*1000000n<=mass2,'original deletion hypothesis');
    check(199n*extra<=30n*missing,'actual wedge charging');
    if(extra>0n)result.positiveOutsideCases++;
    const sizes=Array.from({length:5},(_,j)=>sum(w.filter((_,k)=>labels[k]===j)));
    for(const target of [mass/2-mass/12500,mass/2,mass/2+mass/12500]){
      const line=Q(5*target-2*mass,25*mass);let average=Q(0);
      for(let i=0;i<5;i++)for(const direction of [1,4]){
        const j=(i+direction)%5,k=[0,1,2,3,4].find(k=>k!==i&&k!==j&&!ok(i,k)&&!ok(j,k));
        const denom=BigInt(sizes[j]), rem=BigInt(target-sizes[i]-sizes[k]);
        const sel=labels.map((p,v)=>BigInt(w[v])*(p===i||p===k?denom:p===j?rem:0n));
        const energy=edges.reduce((t,[u,v])=>t+sel[u]*sel[v],0n);
        average=add(average,Q(energy,10n*mass2*denom**2n));result.physicalSelectors++;
      }
      check(le(average,sub(line,Q(missing,40n*mass2))),'ten original graph selectors');
      // Enumerate all choices of full vertices and of the only partial one.
      let best=null;
      for(let mask=0;mask<4096;mask++){
        const x=w.map((a,i)=>mask>>i&1?a:0),r=target-sum(x);
        if(r<0||r>Math.max(...w))continue;
        const base=edges.reduce((a,[u,v])=>a+BigInt(x[u])*BigInt(x[v]),0n);
        if(!r)best=best===null||base<best?base:best;
        else for(let j=0;j<w.length;j++)if(x[j]===0&&r<=w[j]){
          const cost=base+BigInt(r)*BigInt(sum(x.filter((_,i)=>has[j][i])));
          best=best===null||cost<best?cost:best;
        }
      }
      check(best!==null&&le(Q(best,mass2),average),'original feasible minimum');
      result.physicalHalfOrLocalMinima++;
    }
    result.physicalGraphs++;
  }
  return result;
}
const result=replay();
console.log(JSON.stringify(result,null,2));
