/* Independent oracle for the swapped-side derivative test (my code).
   Forms are 8x8 alternating bit-matrices: rows 0..3 = U2-side (L), rows 4..7 = U1-side (H). */
static void build_forms(int c, uint8_t F[4][8]) {
    memset(F,0,32);
    /* pure Alt3 on H: polar of (t2t3? ) -> use coordinates H0,H1,H2 like the normalized Q */
    F[0][5]|=1<<6; F[0][6]|=1<<5; F[1][4]|=1<<6; F[1][6]|=1<<4; F[2][4]|=1<<5; F[2][5]|=1<<4;
    for(int r=0;r<4;r++) for(int i=0;i<4;i++) for(int j=0;j<4;j++)
        if((ORB_M4[c][j]>>(4*r+i))&1){ F[r][4+i]^=1u<<j; F[r][j]^=1u<<(4+i); }
}
static int bil(const uint8_t G[8], unsigned a, unsigned b){ int s=0; for(int k=0;k<8;k++) if((a>>k)&1) s^=__builtin_parity(G[k]&b); return s; }
static unsigned vecval(const uint8_t F[4][8], unsigned a, unsigned b){ unsigned o=0; for(int r=0;r<4;r++) o|=(unsigned)bil(F[r],a,b)<<r; return o; }
static unsigned apply4(const uint8_t col[4], unsigned v){ unsigned o=0; for(int i=0;i<4;i++) if((v>>i)&1) o^=col[i]; return o; }
static uint8_t GLc[20160][4]; static int nGL=0;
static void build_gl(void){ for(unsigned m=0;m<65536;m++){ uint8_t col[4]={m&15,(m>>4)&15,(m>>8)&15,(m>>12)&15}; unsigned span=1; int ok=1; for(int i=0;i<4&&ok;i++){ if((span>>col[i])&1){ok=0;break;} unsigned ns=span; for(unsigned v=0;v<16;v++) if((span>>v)&1) ns|=1u<<(v^col[i]); span=ns;} if(ok) memcpy(GLc[nGL++],col,4);} if(nGL!=20160) abort(); }
static uint16_t oracle(const uint8_t F1[4][8], int r0){
    /* Z1[x][y] = set of z with first projection zero at a=(0,y), c=(x,z) */
    uint16_t Z1[16][16]={{0}};
    for(unsigned x=1;x<16;x++) for(unsigned y=1;y<16;y++) for(unsigned z=0;z<16;z++)
        if(vecval(F1, y, (x<<4)|z)==0) Z1[x][y]|=1u<<z;
    uint16_t found=0;
    for(int j=0;j<4;j++){
        uint8_t F2[4][8]; build_forms(j,F2);
        /* Z2[y'][z'] = set of v with second projection zero at a'=(H:y'), c'=(H:z', L:v) */
        static uint16_t Z2[16][16];
        for(unsigned y=1;y<16;y++) for(unsigned z=0;z<16;z++){ Z2[y][z]=0; for(unsigned v=0;v<16;v++) if(vecval(F2, y<<4, (z<<4)|v)==0) Z2[y][z]|=1u<<v; }
        for(int t=0;t<nGL;t++){ const uint8_t *T=GLc[t]; if(apply4(T,r0)!=8) continue;
            uint16_t allowed[16]; int x; for(x=1;x<16;x++){ uint16_t bad=1; for(unsigned y=1;y<16;y++){ unsigned Ty=apply4(T,y); for(unsigned z=0;z<16;z++) if((Z1[x][y]>>z)&1) bad|=Z2[Ty][apply4(T,z)]; } allowed[x]=(uint16_t)~bad; if(!allowed[x]) break; }
            if(x<16) continue;
            for(int s=0;s<nGL;s++){ const uint8_t *S=GLc[s]; int ok=1; for(unsigned xx=1;xx<16&&ok;xx++) if(!((allowed[xx]>>apply4(S,xx))&1)) ok=0; if(ok) return 1; }
        }
    }
    return found;
}
