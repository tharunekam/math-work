function checkRankTwoExample(n, p) {
  const prime = p > 1 && Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(d=>p%d!==0);
  if (!prime) throw new Error("modulus is not prime");
  const L=6*(n-1)+1, maximum=6*(n-1)*(L+1);
  if (maximum>=p) throw new Error("wraparound arises");
  const points=[];for(let j=0;j<n;j++)for(let i=0;i<n;i++)points.push([i+L*j,j]);
  let sums=new Map([[0,0]]);
  for(let s=1;s<=6;s++){
    const next=new Map();
    for(const [a,A] of sums)for(const [b,B] of points){
      const v=(a+b)%p, image=(A+B)%p;
      if(next.has(v)&&next.get(v)!==image)throw new Error("Freiman violation");
      next.set(v,image);
    }sums=next;
  }
  let max=0;let witness=null, lines=0;
  for(let slope=0;slope<p;slope++){
    const hits=new Uint16Array(p);
    for(const [x,y] of points)hits[((y-slope*x)%p+p)%p]++;
    for(let c=0;c<p;c++){if(hits[c]>max){max=hits[c];witness=[slope,c];}lines++;}
  }
  if(max!==n)throw new Error("incidence bound");
  return {n,prime:p,digit_step:L,point_count:points.length,sixfold_sum_count:sums.size,
    largest_sixfold_natural_sum:maximum,affine_lines_checked:lines,largest_agreement:max,example_best_line:witness};
}

console.log(JSON.stringify(checkRankTwoExample(6,1009), null, 2));
