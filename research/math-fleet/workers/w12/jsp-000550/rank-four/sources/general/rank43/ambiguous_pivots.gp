pivs=matindexrank(Mod(hm9,2))[2];
for(i=1,#pivs,my(a=gu9[pivs[i]],ifs=idealfactor(bf9,a));if(sum(k=1,matsize(ifs)[1],!setsearch(qs,ifs[k,1].p)),error("not an S-unit"));print("pivot ",pivs[i]," element ",lift(a)));
