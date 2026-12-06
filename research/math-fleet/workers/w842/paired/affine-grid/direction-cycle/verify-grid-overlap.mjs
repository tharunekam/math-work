// Check six-point overlaps of affine grids in the three prime fields used in the construction.
function combinations(values,n) {
  const out=[];
  function visit(start,selected) {
    if (selected.length===n) { out.push(selected.slice()); return; }
    for (let i=start;i<=values.length-(n-selected.length);i++) {
      selected.push(values[i]); visit(i+1,selected); selected.pop();
    }
  }
  visit(0,[]); return out;
}
function primeLayers(p) {
  const directions=Array.from({length:p},(_,i)=>[1,i]).concat([[0,1]]);
  const output=[];
  const mod=x=>(x%p+p)%p;
  for (let i=0;i<directions.length;i+=2) {
    const [a,b]=directions[i], [c,d]=directions[i+1];
    let inv=1;
    while(inv<p && mod(inv*(a*d-b*c))!==1) inv++;
    if(inv===p) throw new Error("singular layer");
    const x=[], y=[],point=Array(p*p);
    for(let z=0;z<p*p;z++) {
      const u=z%p, v=Math.floor(z/p);
      x[z]=mod(inv*(d*u-c*v)); y[z]=mod(inv*(a*v-b*u));
      point[p*x[z]+y[z]]=z;
    }
    output.push({x,y,point});
  }
  return output;
}
function verify(p) {
  const layers=primeLayers(p), coords=Array.from({length:p},(_,i)=>i);
  const counts=Array.from({length:1<<p},(_,i)=>i.toString(2).replace(/0/g,"").length);
  let firstGrids=0,sixTests=0,fiveWitness=null;
  const faces={};
  for(const n of [8,9]) for(const t of [5,6]) {
    faces[n+"-"+t]=combinations(Array.from({length:n},(_,i)=>i),t);
  }
  function fits(points,layer,chosen) {
    let x=0,y=0;
    for(const index of chosen) {const z=points[index];x|=1<<layer.x[z];y|=1<<layer.y[z];}
    const a=counts[x],b=counts[y];
    return (a<=2&&b<=4)||(a<=4&&b<=2)||(a<=3&&b<=3);
  }
  for(let i=0;i<layers.length;i++) {
    for(const [width,height] of [[2,4],[3,3]]) {
      for(const dx of combinations(coords.slice(2),width-2)) {
        for(const dy of combinations(coords.slice(1),height-1)) {
          const X=[0,1,...dx],Y=[0,...dy];
          for(const transpose of width===height?[false]:[false,true]) {
            const points=X.flatMap(x=>Y.map(y=>layers[i].point[transpose?y*p+x:x*p+y]));
            firstGrids++;
            for(let j=0;j<layers.length;j++) {
              if(i===j) continue;
              for(const six of faces[points.length+"-6"]) {
                sixTests++;
                if(fits(points,layers[j],six)) throw new Error("six-point overlap");
              }
              if(!fiveWitness) for(const five of faces[points.length+"-5"]) {
                if(fits(points,layers[j],five)) {
                  fiveWitness={layers:[i,j],points:five.map(k=>points[k])};break;
                }
              }
            }
          }
        }
      }
    }
  }
  if(!fiveWitness) throw new Error("missing sharp witness");
  return {prime:p,firstGrids,sixTests,maximum:5,fiveWitness};
}
console.log(JSON.stringify([5,7,11].map(verify)));
