// Every leaf is an inclusion-maximal assignment avoiding all forbidden rows.
void visit(Bits kept, Bits absent){
    ++nodes;
    for(;;){
        Bits force_keep=0,force_absent=0;
        for(Bits row:rows){
            if(row&absent)continue;
            Bits rest=row&~kept;
            if(!rest)return;
            if(std::has_single_bit(rest))force_absent|=rest;
        }
        for(Bits candidates=universe&~kept;candidates;candidates&=candidates-1){
            int i=first(candidates);Bits bit=one(i), only=0;bool multiple=false;
            for(Bits row:incident[i]){
                if(row&(absent&~bit))continue;
                if(only){multiple=true;break;}
                only=row;
            }
            if(!only)force_keep|=bit;
            else if(!multiple && (absent&bit))force_keep|=only&~bit;
        }
        if((force_keep&(absent|force_absent))||(force_absent&kept))return;
        if(!(force_keep&~kept)&&!(force_absent&~absent))break;
        kept|=force_keep;absent|=force_absent;
    }
    Bits remaining=universe&~(kept|absent);
    if(!remaining){inspect(kept);return;}
    // Branch first on a variable in a short unhit obstruction.
    int best_length=8;Bits choice=remaining&-remaining;
    for(Bits row:rows)if(!(row&absent)){
        Bits tail=row&remaining;int length=std::popcount(tail);
        if(length<best_length){best_length=length;choice=tail&-tail;}
        if(length==2)break;
    }
    visit(kept|choice,absent);visit(kept,absent|choice);
}
