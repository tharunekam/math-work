// Keep the two geometric precedence orders and reassign the oblong labels.
// Distance two in arbitrary transpositions consists of 3-cycles and two
// disjoint swaps. Both rotations of each reassigned tile remain available.
export function reassignTwoSwaps(labels,first,second,side,orient,orientationBudget=100000) {
  const n=labels.length,assignment=labels.slice(),rank=new Int16Array(n);
  second.forEach((v,i)=>rank[v]=i);
  const horizontal=first.map((j,p)=>first.slice(0,p).filter(i=>rank[i]<rank[j]));
  const vertical=first.map((j,p)=>first.slice(0,p).filter(i=>rank[i]>rank[j]));
  const right=new Int16Array(n),top=new Int16Array(n);
  const tally={assignments:0,minimumExtentFailures:0,orientationChecks:0,orientationNodes:0,capped:0};
  let witness=null;
  function test(){
    tally.assignments++;
    for(let p=0;p<n;p++){
      const j=first[p];let x=0,y=0;
      for(const i of horizontal[p])x=Math.max(x,right[i]);
      for(const i of vertical[p])y=Math.max(y,top[i]);
      right[j]=x+assignment[j];top[j]=y+assignment[j];
      if(right[j]>side||top[j]>side){tally.minimumExtentFailures++;return;}
    }
    tally.orientationChecks++;
    const r=orient(assignment,first,second,side,{cap:orientationBudget});
    tally.orientationNodes+=r.stats.nodes;if(r.status==="UNKNOWN")tally.capped++;
    if(r.witness)witness={assignment:assignment.slice(),tiles:r.witness};
  }
  function swap(i,j){[assignment[i],assignment[j]]=[assignment[j],assignment[i]];}
  function once(i,j){swap(i,j);test();swap(i,j);}
  function twice(a,b,c,d){swap(a,b);once(c,d);swap(a,b);}
  test();
  for(let a=0;a<n&&!witness;a++)for(let b=a+1;b<n&&!witness;b++){
    once(a,b);
    for(let c=b+1;c<n&&!witness;c++){
      twice(a,b,b,c);if(witness)break;twice(b,c,a,b);
      for(let d=c+1;d<n&&!witness;d++){
        twice(a,b,c,d);if(witness)break;
        twice(a,c,b,d);if(witness)break;twice(a,d,b,c);
      }
    }
  }
  return {tally,witness};
}
