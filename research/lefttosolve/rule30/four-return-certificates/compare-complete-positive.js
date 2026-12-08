'use strict';
function compareComplete(wide, cone, extra) {
  if(wide.width!==160 || cone.width!==100 || ![2**37,2**38].includes(wide.time) || cone.time!==wide.time) throw Error('unexpected archive');
  const mask=(1n<<100n)-1n, rows=new Map(wide.samples.map(row=>[row.time,row]));
  const checked=new Set();
  function compare(time,bits) {
    if(checked.has(time) || !rows.has(time)) throw Error('time '+time);
    const ww=rows.get(time);
    if((BigInt('0x'+ww.state)&mask)!==bits) throw Error('physical row '+time);
    let fail=null;
    for(let j=0;j<50;j++) {
      if((bits>>BigInt(2*j+1))&1n){fail=j;break;}
      bits=(bits^((bits<<1n)|(bits<<2n)))&mask;
    }
    if(fail!==(ww.firstWhiteFailure!==null&&ww.firstWhiteFailure<50?ww.firstWhiteFailure:null)) throw Error('gate '+time);
    checked.add(time);
    return fail;
  }
  for(const s of cone.samples) if(compare(s.time,BigInt('0x'+s.state))!==s.firstWhiteFailure) throw Error('cone gate '+s.time);
  for(const s of extra.additional_checkpoints) {
    if(s.time%2**32!==0 || s.upper_twelve_bit_tiles.length!==3) throw Error('checkpoint');
    let x=1n;
    for(const [i,tile] of s.upper_twelve_bit_tiles.entries()){
      if(!Number.isInteger(tile)||tile<0||tile>=4096) throw Error('tile');
      x|=BigInt(tile)<<BigInt(64+12*i);
    }
    compare(s.time,x);
  }
  if(checked.size!==rows.size || rows.size!==(wide.time===2**37?143:178) || cone.samples.length!==(wide.time===2**37?125:160)) throw Error('coverage');
  function nextGate(x) {
    for(let t=0;t<4;t++) x^=(x<<1n)|(x<<2n);
    for(let j=0;j<50;j++) {
      if((x>>BigInt(2*j+1))&1n) return j;
      x^=(x<<1n)|(x<<2n);
    }
    return null;
  }
  for(const ss of [wide.samples,cone.samples])
    if(nextGate(BigInt('0x'+ss.find(s=>s.time===2**37).state))!==48) throw Error('endpoint plus four');
  const next = nextGate(BigInt('0x'+wide.samples.find(s=>s.time===wide.time).state));
  if(nextGate(BigInt('0x'+cone.samples.find(s=>s.time===cone.time).state))!==next)throw Error('different terminal continuation');
  return {width:100,ticks:wide.time,ordinary_snapshots:cone.samples.length,independent_checkpoint_snapshots:checked.size-cone.samples.length,all_snapshots:checked.size,first_failed_test_at_endpoint_plus_four:next};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  console.log(JSON.stringify(compareComplete(...process.argv.slice(2).map(read)),null,2));
}
