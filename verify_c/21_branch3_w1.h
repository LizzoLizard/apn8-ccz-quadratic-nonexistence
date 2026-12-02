#ifndef APN8_BRANCH3_W1_H
#define APN8_BRANCH3_W1_H

#include <stdint.h>

/* Bit y is set when the four W1 components evaluated at (0,y)
   span y-perp after projection onto U2*. */
static uint16_t rank3_directions(const uint8_t components[4][4]) {
    uint16_t directions = 0;
    for (unsigned y = 1; y < 16; ++y) {
        uint8_t pivots[4] = {0};
        unsigned rank = 0;
        for (int component = 0; component < 4; ++component) {
            uint8_t row = 0;
            for (int i = 0; i < 4; ++i) {
                if ((y >> i) & 1) row ^= components[component][i] & 15;
            }
            while (row) {
                int bit = 31 - __builtin_clz((unsigned)row);
                if (pivots[bit]) row ^= pivots[bit];
                else {
                    pivots[bit] = row;
                    ++rank;
                    break;
                }
            }
        }
        if (rank == 3) directions |= (uint16_t)(1u << y);
    }
    return directions;
}

static uint16_t common_radical_directions(const uint8_t rows[4]) {
    uint16_t directions = 0;
    for (unsigned y = 1; y < 16; ++y) {
        if (!(__builtin_parity(y & rows[0]) || __builtin_parity(y & rows[1]) ||
              __builtin_parity(y & rows[2]) || __builtin_parity(y & rows[3]))) {
            directions |= (uint16_t)(1u << y);
        }
    }
    return directions;
}

#endif
