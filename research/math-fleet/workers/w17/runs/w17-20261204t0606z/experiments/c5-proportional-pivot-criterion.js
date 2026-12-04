"use strict";

// Verify the finite incidences used in the proportional pivot-class proof and
// replay the weighted examples in exact integer arithmetic.
function verifyTwinCriterion() {
  const vertices = Array.from({length: 16}, (_, i) => i);
  const contains = (m, i) => Boolean(m & (1 << i));
  function adjacent(i, j) {
    if (i < 8 && j < 8) return [3,4,5].includes((j-i+8)%8);
    if (i < 8) return (i < 3 ? [0,3] : i < 6 ? [1,4] : [2,5]).includes(j-8);
    if (j < 8) return adjacent(j,i);
    const t=i-8, u=j-8;
    if (t<6 && u<6) return (t+1)%6===u || (u+1)%6===t;
    if (t===6) return [0,2,4,7].includes(u);
    if (t===7) return [1,3,5,6].includes(u);
    return adjacent(j,i);
  }
  const neighbors = vertices.map(i=>vertices.reduce((m,j)=>m|(adjacent(i,j)?1<<j:0),0));
  const edges = vertices.flatMap(i=>vertices.filter(j=>j>i&&adjacent(i,j)).map(j=>[i,j]));
  const members = m=>vertices.filter(v=>contains(m,v));
  const subset = vs=>vs.reduce((m,v)=>m|1<<v,0);
  const independent = m=>members(m).every(v=>!(neighbors[v]&m));
  function check(x, description) { if(!x) throw Error(description); }
  const independentMasks=[], cycles=[];
  for(let mask=0;mask<65536;mask++) {
    if(independent(mask)) independentMasks.push(mask);
    const vs=members(mask);
    if(vs.length!==5||!vs.every(v=>members(neighbors[v]&mask).length===2))continue;
    const order=[vs[0],vs.find(v=>adjacent(vs[0],v))];
    while(order.length<5) order.push(vs.find(v=>!order.includes(v)&&adjacent(order.at(-1),v)));
    const classes=order.map((_,i)=>subset(vertices.filter(v=>
      (neighbors[v]&mask)===subset([order[(i+1)%5],order[(i+4)%5]]))));
    const good=classes.reduce((a,b)=>a|b,0), bad=65535^good, extra=good&~mask;
    const rows=[];
    for(let i=0;i<5;i++)for(let phase=0;phase<2;phase++) {
      const h=(i+2)%5, j=(i+(phase?4:3))%5, end=phase?i:h;
      const F=classes[i]|classes[h], literalFull=subset([order[i],order[h]]);
      const B=subset(members(bad).filter(v=>!(neighbors[v]&literalFull)));
      check(independent(F)&&independent(classes[j]),"Independent trial classes");
      check(members(classes[j]).every(v=>!(neighbors[v]&F&~classes[end])),"Only endpoint class adjacent");
      rows.push({i,j,F,B,p:order[j]});
    }
    for(const b of members(bad)) {
      const n=members(neighbors[b]&mask).length;
      check(n<=1,"Bad pattern size");
      const selected=rows.filter(k=>contains(k.B,b));
      check(selected.length===(n?6:10),"Selected count");
      check(selected.filter(k=>adjacent(b,k.p)).length<=2,"Pivot count");
      for(const u of members(neighbors[b]&extra)) {
        const charged=selected.filter(k=>contains(k.F,u)||(contains(classes[k.j],u)&&!adjacent(b,k.p)));
        check(charged.length<=(n?3:6),"Bad-to-extra edge count");
      }
    }
    cycles.push({mask,order,classes,bad,extra,rows});
  }
  check(cycles.length===158&&edges.length===41&&independentMasks.length===443,"Canonical graph counts");
  const inputs=[
    {cycle:3601,a:[19944,38,11,4039,11590,2801,9,5,1583,19978,19978,19982,19,0,20,4]},
    {cycle:3841,a:[1999622,27,142,423098,53317,615538,18,22,908038,1999847,1861618,1999913,195,17,199,138390]}
  ];
  const examples=inputs.map(input=>{
    const a=input.a.map(BigInt), c=cycles.find(k=>k.mask===input.cycle);
    const mass=m=>members(m).reduce((total,v)=>total+a[v],0n);
    const energy=b=>edges.reduce((total,[i,j])=>total+2n*b[i]*b[j],0n);
    const S=mass(65535), e=mass(c.bad), tau=mass(c.extra), cross=[0n,0n];
    for(const b of members(c.bad))
      cross[Number(Boolean(neighbors[b]&c.mask))]+=a[b]*mass(neighbors[b]&c.extra);
    const left=75n*e*e+30n*cross[0]+15n*cross[1], right=2n*e*S;
    const alpha=independentMasks.reduce((largest,m)=>mass(m)>largest?mass(m):largest,0n);
    check(5n*alpha<2n*S&&2n*mass(255)<=S&&mass(38144)<=mass(27136),"Weight hypotheses");
    check(left<=right,"Quadratic criterion");
    check(25n*(3n*e+2n*tau)>2n*S&&5n*(13n*e+6n*tau)>2n*S,"Outside literal cells");
    const trials=c.rows.map(k=>{
      const P=c.classes[k.j],Y=mass(P),R=S-2n*mass(k.F)-2n*mass(k.B);
      check(Y>0n&&R>=0n&&R<=2n*Y,"Feasible proportional pivot");
      const b=a.map((v,i)=>v*(contains(k.F|k.B,i)?2n*Y:contains(P,i)?R:0n));
      return {start:k.i,pivot:k.j,numerator:energy(b),denominator:(2n*S*Y)**2n};
    });
    const best=trials.reduce((x,y)=>x.numerator*y.denominator<=y.numerator*x.denominator?x:y);
    check(25n*best.numerator<=best.denominator,"Sparse fractional half");
    return {cycle:c.mask,order:c.order,weights:input.a,S,e,tau,cross0:cross[0],cross1:cross[1],
      scaledCriterionLeft:left,scaledCriterionRight:right,alpha,core:mass(255),outerA:mass(38144),outerB:mass(27136),
      wholeOrderedEnergy:energy(a),best,trials};
  });
  return {scope:"Exact finite incidence and example replay for a sufficient quadratic condition",
    edges:edges.length,independentMasks:independentMasks.length,cycles:cycles.length,assignments:10*cycles.length,examples};
}
if(typeof module!=="undefined")module.exports={verifyTwinCriterion};
if(typeof require!=="undefined"&&require.main===module)
  console.log(JSON.stringify(verifyTwinCriterion(),(_,x)=>typeof x==="bigint"?x.toString():x,2));
