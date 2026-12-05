// Every future prime block in this example has rank index above 2^100000.
function test(ok,description){if(!ok)throw new Error(description);}
function grid(x,bits,offset) {
  const n=(2n**BigInt(bits))+BigInt(offset), H=2n**BigInt(24*x);
  const rows=[], all=new Set(), linear=new Set(), fixed=[13n,719n,92536657n];
  const f=[0n,1n];
  for(let i=2;i<=12*x+6;i++)f.push(f[i-2]+f[i-1]);
  test(H<=n/2n && n*n<2n**100000n,'height cutoff');
  const start=Math.floor(x/2);
  let worst=x;
  for(let t=2;t<=x;t++) {
    const sq=f[t]**2n;
    const a=(n-sq)%2n===1n?3:4;
    const choices=[];
    for(let j=start;j<x;j++){
      const s=a+12*j, d=n-f[s]-sq;
      test(d>0n && d%2n===1n && n-H<=d && d<n,'window or parity');
      if(fixed.some(b=>d%b===0n))continue;
      const key=d.toString();
      test(!all.has(key),'residual repeated across grid');
      all.add(key);choices.push(s);
    }
    worst=Math.min(worst,choices.length);
    const match=choices.find(k=>!linear.has(k));
    if(match!==undefined)linear.add(match);
    rows.push(choices.length);
  }
  test(linear.size>=Math.min(rows.length,worst),'greedy matching bound');
  return {indices:x,target_power_of_two:bits,offset,window_power_of_two:24*x,
    square_indices:rows.length,minimum_good_row_degree:worst,
    distinct_odd_residuals:all.size,greedy_matching:linear.size,survivors_per_row:rows};
}
function results(){return {tests:[[40,10000,11],[40,10000,12],[80,18000,13],[160,44000,287]].map(t=>grid(...t))};}

console.log(JSON.stringify(results(),null,2));
