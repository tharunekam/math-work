// Exhaust every coloring of K_n for the indicated (n,number of labels).
// Degrees and label totals are maintained directly along the enumeration tree.
function census(n,colors){
  const pairs=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)pairs.push([i,j]);
  const deg=Array.from({length:n},()=>new Uint8Array(colors));
  const cnt=new Uint8Array(colors);
  let words=0,zeroRare=0,tight=0,minGap=Infinity;
  function leaf(){
    let rare=0,pop=0;
    for(let c=0;c<colors;c++){if(cnt[c]>n)pop++;else if(cnt[c])rare++;}
    let k=0,all=0;
    for(let i=0;i<n;i++){
      let rich=false,any=false;
      for(let c=0;c<colors;c++)if(deg[i][c]>2){any=true;if(cnt[c]>n)rich=true;}
      k+=Number(rich);all+=Number(any);
    }
    const g=n-k;
    if(2*(k+1)*pop>k*(n-1))throw Error("popular incidence budget");
    if(g*(n-1)>2*n*(k+1)*rare)throw Error("popular-center mass");
    if(all<n&&n-1>2*(all+1)*rare)throw Error("one ordinary pin");
    const gap=(2*rare+1)*(k+1)-n;
    if(gap<0)throw Error("unrestricted size bound");
    minGap=Math.min(minGap,gap);tight+=Number(gap===0);zeroRare+=Number(rare===0);words++;
  }
  function visit(i){
    if(i===pairs.length){leaf();return;}
    const [x,y]=pairs[i];
    for(let c=0;c<colors;c++){
      cnt[c]++;deg[x][c]++;deg[y][c]++;visit(i+1);deg[y][c]--;deg[x][c]--;cnt[c]--;
    }
  }
  visit(0);
  return {n,colors,words,zero_rare_colorings:zeroRare,tight_size_bound:tight,minimum_slack:minGap};
}
function run(){
  const cases=[[2,3],[3,3],[4,3],[5,3],[6,3],[7,2]].map(([n,c])=>census(n,c));
  return {cases,total:cases.reduce((s,x)=>s+x.words,0),failures:0};
}
console.log(JSON.stringify(run(),null,2));
