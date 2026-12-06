/** Load the published W101 LEB128 stream given UZIP.js and GitHub's base64.
 * UZIP.parse inflates the ZIP; combined.delta.gz is itself a gzip member. */
export function historicalMasks(UZIP,base64,visit) {
  const zip=Uint8Array.fromBase64(base64.replace(/\s/g,''));
  const files=UZIP.parse(zip.buffer),gz=files['combined.delta.gz'];
  if(!gz||gz[0]!==31||gz[1]!==139||gz[2]!==8)throw Error('Unexpected nested gzip');
  let off=10,flags=gz[3];if(flags&4)off+=2+gz[off]+(gz[off+1]<<8);
  for(const flag of[8,16])if(flags&flag)while(gz[off++]){}
  if(flags&2)off+=2;
  const bytes=UZIP.inflateRaw(gz.subarray(off,-8));
  if(bytes.length!==6116399)throw Error('Incorrect historical stream length');
  let value=0n,shift=0n,previous=0n,count=0;
  for(const b of bytes){value|=BigInt(b&127)<<shift;
    if(b&128){shift+=7n;continue;}
    if(!value)throw Error('Nonpositive delta');previous+=value;visit(previous);count++;
    value=0n;shift=0n;
  }
  if(shift||count!==1047721)throw Error('Incomplete historical stream');
  return {count,bytes:bytes.length};
}
