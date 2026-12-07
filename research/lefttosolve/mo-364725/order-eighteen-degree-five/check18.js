function check(){
  const fail=(p)=>{throw Error(p)};
  let cases6=0,cases5=0;const profiles=new Set();
  for(const d of [5,6]){
    const outside=18-d,extra=17-2*d;
    for(let c=d*2;c<=outside;c++)for(let e=d*4;e<=2*c;e++)for(let l=0;l<=outside-c;l++)for(let t=0;t<=outside-c-l;t++){
      const h=outside-c-l-t;
      for(let A=0;A<=extra;A++)for(let B=0;B<=extra-A;B++){
        const H=extra-A-B;
        if(e+2*A>2*c+2*l||B>3*t||(H>0&&l+t+h<3))continue;
        if(d===6){cases6++;fail("degree six feasible")}
        if(H>1||(h>0&&H<3)||(H>0&&t+h<3))continue;
        cases5++;
        if(h!==0)fail("high row");
        if(!(t===2&&c+l===11&&H===0&&A===1&&B===6||t===3&&c===10&&l===0&&A===0&&(H===0&&B===7||H===1&&B===6)))fail("unexpected degree-five profile");
        profiles.add([c,e,l,t,h,A,B,H].join(","));
      }
    }
  }
  const combos=(n,k)=>{let a=[];const go=(p,start)=>{if(p.length===k){a.push(p);return}for(let i=start;i<n;i++)go([...p,i],i+1)};go([],0);return a};
  const pairs=T=>[[T[0],T[1]],[T[0],T[2]],[T[1],T[2]]];
  const cf=(T,E)=>pairs(T).map(p=>p.join(",")+"|"+E.join(","));
  const rows=(T,E)=>pairs(T).flatMap(p=>E.map(x=>p.join(",")+"|"+x));
  let pairCases=0,pairSurvivors=0,maxOverlap=0;
  for(const T of combos(6,3))for(const U of combos(6,3))for(const E of combos(4,2))for(const D of combos(4,2)){
    const X=cf(T,E),Y=cf(U,D);
    if(X.some(x=>Y.includes(x)))continue;
    pairCases++;
    const R=rows(T,E),S=rows(U,D),overlap=R.filter(x=>S.includes(x)).length;
    maxOverlap=Math.max(maxOverlap,overlap);
    if(overlap>3)fail("overlap bound");
    if(new Set([...R,...S]).size<=11){pairSurvivors++;if(new Set([...T,...U]).size>4||new Set([...R,...S]).size<9)fail("two-row packing")}
  }
  let highChoices=0,minHighRows=Infinity;
  const P=pairs([0,1,2]),E=pairs([0,1,2]);
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
    const skip=[a,b,c],R=new Set();
    E.forEach((e,i)=>P.forEach((p,j)=>{if(skip[i]!==j)e.forEach(x=>R.add(p.join(",")+"|"+x))}));
    highChoices++;minHighRows=Math.min(minHighRows,R.size);if(R.size<6)fail("high forced rows");
  }
  let d=4,bounds=[d];for(let k=0;k<7;k++)bounds.push(d*=2);
  return {degree6_feasible:cases6,degree5_feasible:cases5,degree5_profiles:[...profiles].sort(),disjoint_two_family_cases:pairCases,two_family_at_most_eleven:pairSurvivors,max_overlap:maxOverlap,high_family_choices:highChoices,min_high_forced_rows:minHighRows,order10_through17_bounds:bounds};
}
console.log(JSON.stringify(check(),null,2));
