"use strict";
function replayTagged(source) {
  const flag=new Uint8Array(710001).fill(1),pi=new Uint32Array(flag.length);
  flag[0]=flag[1]=0;
  for(let p=2;p*p<flag.length;p++)if(flag[p])for(let n=p*p;n<flag.length;n+=p)flag[n]=0;
  for(let n=1;n<flag.length;n++)pi[n]=pi[n-1]+flag[n];
  const packetText=source.match(/^private def tinyPacket \(i : ℕ\) : ℕ := (.*)$/m)[1];
  const packets=[...packetText.matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
  if(packets.length!==15)throw Error("unexpected packed count");
  for(let n=0;n<3840;n++){
    const i=Math.max(0,Math.floor((n-1)/2)),value=n===2?1:Number((packets[Math.floor(i/128)]>>BigInt(10*(i%128)))%1024n);
    if(value!==pi[n])throw Error("small rank "+n);
  }
  const match=source.match(/^private def dataRows : List Row := \[(.*)\]$/m);
  const rows=[...match[1].matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(q=>q.slice(1).map(Number));
  const ps=Array.from({length:812},(_,i)=>i).filter(p=>flag[p]).reverse();
  if(rows.length!==ps.length||rows.some(([p,r,s],i)=>p!==ps[i]||r!==pi[p]||s!==(p+1)**2))throw Error("actual tagged primes");
  const period=30030,wheel=new Uint16Array(period+1);
  for(let n=1;n<=period;n++)wheel[n]=wheel[n-1]+Number([2,3,5,7,11,13].every(p=>n%p!==0));
  const stats={calls:0,wheel:0,small:0,squares:0,branch:0,old_small_table:0,old_rank_beyond_small_table:0,old_prime_rank_in_small_table:0,square_tests:0};
  function evaluate(i,t){
    stats.calls++;
    const [p,rank,square]=rows[i];
    if(p===13){stats.wheel++;return Math.floor(t/period)*wheel[period]+wheel[t%period];}
    if(t<p){stats.small++;return t===0?0:1;}
    stats.square_tests++;
    if(t<square){
      stats.squares++;if(t<3840)stats.old_small_table++;else stats.old_rank_beyond_small_table++;
      if(p<3840)stats.old_prime_rank_in_small_table++;
      return 1+pi[t]-rank;
    }
    stats.branch++;return evaluate(i+1,t)-evaluate(i+1,Math.floor(t/p));
  }
  const checked=[];
  for(const m of source.matchAll(/^theorem rough_(\d+) : roughFor WheelTableA10425.fast (\d+) (\d+) = (\d+)/gm)){
    const x=+m[2],y=+m[3],expected=+m[4],i=rows.findIndex(([p])=>p<=y);
    const got=evaluate(i,x);if(got!==expected)throw Error("rough count "+x);checked.push([x,y,got]);
  }
  if(checked.length!==64)throw Error("incomplete anchor set");
  return {rows:rows.length,small_rank_packets:packets.length,small_rank_values:3840,period_totient:wheel[period],counted_anchors:checked.length,visits:stats,checked};
}
module.exports={replayTagged};
if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path"),name="OeisA247824.conjecture_2.R2.H2.R1.H1.lean";
  console.log(JSON.stringify(replayTagged(fs.readFileSync(path.join(__dirname,name),"utf8")),null,2));
}
