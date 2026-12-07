/** Enumerate by complete parity words on each of the two physical sublattices. */
export function validParities() {
  const result={};
  for(const n of [22,23]){
    const rows={};for(let k=9;k<=14;k++)rows[k]=[];
    for(let w=0;w<2**n;w++){
      let v=w-((w>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);
      const size=(((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
      if(size<9||size>14)continue;
      let clean=true;
      for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){clean=false;break;}
      if(clean)rows[size].push(w);
    }
    result[n]=rows;
  }
  return result;
}
